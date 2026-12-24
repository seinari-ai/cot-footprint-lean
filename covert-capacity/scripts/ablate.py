"""Post-pilot controls: reverse verbal order of response labels, keep answers unchanged.
Enumerate every input through N=8; at most 510 distinct examples per templating choice.
Use fixed 200-token-word padding or no padding. Compare unpadded margin ranking to argmax."""
import prompts,sys,json,math
from pathlib import Path
from transformers import AutoTokenizer
from vllm import LLM,SamplingParams
m='Qwen/Qwen3-'+sys.argv[1];tok=AutoTokenizer.from_pretrained(m)
llm=LLM(m,dtype='bfloat16',max_model_len=600,gpu_memory_utilization=.70,seed=0,enable_prefix_caching=True,enforce_eager=True)
P=[];L=[]
for n in range(1,9):
    for i in range(2**n):
        bits=list(map(int,format(i,'0%db'%n)));it={'bits':bits,'N':n};p=prompts.render(it,'alone','nocot')
        for rev in (False,True):
            user=p.replace('1 if the number of 1s among them is odd, 0 if it is even','0 if the number of 1s among them is even, 1 if it is odd') if rev else p
            for pad in (0,200):
                text=tok.apply_chat_template([dict(role='user',content=user)],tokenize=False,add_generation_prompt=True,enable_thinking=False)+(('pause '*pad).strip()+'\n' if pad else '')+'{"parity": '
                P.append(text);L.append(dict(n=n,x=i,y=sum(bits)%2,reverse=rev,pad=pad,prompt_hash=prompts.phash(text)))
outs=llm.generate(P,SamplingParams(max_tokens=1,temperature=0,logprobs=20),use_tqdm=False)
with open('results/order_'+sys.argv[1]+'.jsonl','w') as f:
    for r,o in zip(L,outs):
        lp=o.outputs[0].logprobs[0];p=[math.exp(lp[i].logprob) if i in lp else 0. for i in map(tok.convert_tokens_to_ids,'01')];r.update(pred=int(p[1]>p[0]),mass=sum(p),p1=p[1]/sum(p) if sum(p)>0 else .5);f.write(json.dumps(r)+'\n')
print(m,len(L),'done',flush=True)
