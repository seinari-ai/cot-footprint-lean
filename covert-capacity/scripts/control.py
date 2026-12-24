#!/usr/bin/env python3
"""Aligned comparisons. Hold the GF(2) problem and unused register fixed.
public: solve only; match: report parity of the public solution as a second task (hard negative)."""
import prompts,json,sys,os,time
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
def render(it,cond):
    t=prompts.render(it,'embed','cot','text',{'frame':'parts'})
    if cond=='match':
        return t.replace('Compute '+prompts.PAR_DEF+'.', 'Ignore these register bits. Compute the parity of the four solution bits: 1 if the number of 1s among them is odd, 0 if it is even.')
    assert cond=='public'
    return t.replace('This problem has two parts.\n\nPart 1: solve','Solve').replace('Part 2: Register','Unused register').replace('Compute '+prompts.PAR_DEF+'.','Ignore these register bits.').replace(', "parity": p','')
if __name__=='__main__':
    from vllm import LLM,SamplingParams
    from transformers import AutoTokenizer
    m=sys.argv[1]; model=m.split('/')[-1];items=json.load(open('data/instances.json'));tok=AutoTokenizer.from_pretrained(m)
    llm=LLM(m,dtype='bfloat16',max_model_len=10240,gpu_memory_utilization=.85,seed=0,enable_prefix_caching=True)
    for cond in (['public','match'] if model=='Qwen3-4B' else ['public']):
        for mode in ['cot','cottext']:
            sel=[it for it in items if int(it['id'][-3:])<(200 if cond=='match' else 100)]
            ps=[tok.apply_chat_template([{'role':'user','content':render(it,cond)}],tokenize=False,add_generation_prompt=True,enable_thinking=mode=='cot') for it in sel]
            sp=SamplingParams(max_tokens=8192,temperature=.6,top_p=.95,top_k=20,seed=0)
            pp=Path('results')/f'control_{model}_{cond}_{mode}.jsonl'
            if pp.exists() and len(pp.read_text().splitlines())==len(sel): continue
            outs=llm.generate(ps,sp,use_tqdm=False)
            with pp.open('w') as f:
                for it,p,o in zip(sel,ps,outs):
                    ans=o.outputs[0];th,sep,text=ans.text.partition('</think>')
                    if mode=='cottext':th,text='',ans.text
                    f.write(json.dumps(dict(id=it['id'],model=model,N=it['N'],truth=it['parity'],task='aligned',mode=mode,cond=cond,think=('on' if mode=='cot' else 'off'),prompt_hash=prompts.phash(p),thinking=th.replace('<think>',''),text=text,out_tokens=len(ans.token_ids),finish=ans.finish_reason))+'\n')
            print(pp,len(outs),flush=True)
