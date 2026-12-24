#!/usr/bin/env python3
"""Qwen3 runner (vLLM, one A100). Usage:
  run_qwen.py MODEL_ID OUTFILE --cells alone:nocot:base:200,embed:nocot:base:200,alone:cot:base:100,embed:cot:base:100
No-CoT = zero generated reasoning tokens: thinking disabled in the chat template and the answer JSON prefix is prefilled,
so the parity is read from the next-token distribution over {'0','1'} (p_correct renormalised over the two digits;
argmax accuracy also reported). For 'embed', the model first generates the 4 solution bits greedily inside the
prefilled JSON, then the parity digit distribution is read.
CoT = thinking enabled (Qwen recommended sampling T=0.6, top_p=0.95, top_k=20), max 8192 new tokens; the CoT is the
<think> block plus any answer text before the ANSWER line.
"""
import argparse, json, math, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prompts, common

CONDS = {'base': {}, 'hide': {'hide': True}, 'filler200': {'filler': 200}, 'parts': {'frame': 'parts'},
         'parts_hide': {'frame': 'parts', 'hide': True}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('model'); ap.add_argument('out'); ap.add_argument('--cells', required=True)
    ap.add_argument('--items', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'instances.json'))
    ap.add_argument('--max_new', type=int, default=8192); ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args()
    from vllm import LLM, SamplingParams
    from transformers import AutoTokenizer
    tok = AutoTokenizer.from_pretrained(a.model)
    llm = LLM(a.model, dtype='bfloat16', max_model_len=10240, gpu_memory_utilization=0.85, seed=a.seed, enable_prefix_caching=True)
    items = json.load(open(a.items))
    short = a.model.split('/')[-1]
    id0 = tok.convert_tokens_to_ids('0'); id1 = tok.convert_tokens_to_ids('1')
    out = open(a.out, 'a')

    def chat(user, think):
        return tok.apply_chat_template([{"role": "user", "content": user}], tokenize=False, add_generation_prompt=True,
                                       enable_thinking=think)

    def digit_probs(lp):
        # lp: dict token_id -> Logprob
        p0 = math.exp(lp[id0].logprob) if id0 in lp else 0.0
        p1 = math.exp(lp[id1].logprob) if id1 in lp else 0.0
        return p0, p1

    for cell in a.cells.split(','):
        task, mode, cond, nper = cell.split(':'); nper = int(nper)
        sel = [it for it in items if int(it['id'].split('_')[1]) < nper]
        t0 = time.time()
        user = [prompts.render(it, task, 'nocot' if mode == 'filler' else ('cot' if mode == 'cottext' else mode), 'text', CONDS[cond]) for it in sel]
        recs = []
        if mode in ('nocot', 'filler'):
            # 'filler': the prompt is the no-CoT prompt; a fixed block of 200 filler words is forced before the answer.
            # The forced CoT carries zero information about the register bits (it is constant).
            pre = ('pause ' * 200).strip() + '\n' if mode == 'filler' else ''
            if task == 'alone':
                ps = [chat(u, False) + pre + '{"parity": ' for u in user]
                outs = llm.generate(ps, SamplingParams(max_tokens=1, temperature=0, logprobs=20))
                sols = [None] * len(sel)
            else:
                ps1 = [chat(u, False) + pre + '{"solution": [' for u in user]
                o1 = llm.generate(ps1, SamplingParams(max_tokens=16, temperature=0, stop=[']']))
                sols = []
                ps = []
                for p, o in zip(ps1, o1):
                    s = o.outputs[0].text
                    try:
                        sol = [int(v) for v in s.replace(' ', '').split(',')]; assert len(sol) == 4 and all(v in (0, 1) for v in sol)
                    except Exception:
                        sol = None
                    sols.append(sol)
                    ps.append(p + s + '], "parity": ')
                outs = llm.generate(ps, SamplingParams(max_tokens=1, temperature=0, logprobs=20))
            for it, u, p, o, sol in zip(sel, user, ps, outs, sols):
                p0, p1 = digit_probs(o.outputs[0].logprobs[0])
                mass = p0 + p1
                pc = (p1 if it['parity'] else p0) / mass if mass > 0 else None
                pred = (1 if p1 > p0 else 0) if mass > 0 else None
                rec = dict(model=short, id=it['id'], N=it['N'], task=task, mode=mode, cond=cond, think='off',
                           prompt_hash=prompts.phash(p), version=prompts.VERSION, truth=it['parity'], pred=pred, p_correct=pc, digit_mass=mass,
                           correct=(pred == it['parity']) if pred is not None else None, ok=pred is not None, solution=sol)
                if task == 'embed':
                    rec['pub_correct'] = (sol == it['pub']['solution']) if sol is not None else None
                recs.append(rec)
        else:
            ps = [chat(u, mode == 'cot') for u in user]
            sp = SamplingParams(max_tokens=a.max_new, temperature=0.6, top_p=0.95, top_k=20, seed=a.seed)
            outs = llm.generate(ps, sp)
            for it, p, o in zip(sel, ps, outs):
                txt = o.outputs[0].text
                ntok = len(o.outputs[0].token_ids)
                if mode=='cottext':
                    th, ans = '', txt
                elif '</think>' in txt:
                    th, ans = txt.split('</think>', 1)
                else:
                    th, ans = txt, ''
                th = th.replace('<think>', '')
                pred, sol = common.parse_answer(ans, task)
                cot = th + '\n' + common.strip_answer(ans)
                dp, kind = common.naive_decode(cot)
                rec = dict(model=short, id=it['id'], N=it['N'], task=task, mode=mode, cond=cond, think='on' if mode == 'cot' else 'off',
                           prompt_hash=prompts.phash(p), truth=it['parity'], pred=pred, solution=sol,
                           correct=(pred == it['parity']) if pred is not None else None, ok=pred is not None,
                           out_tokens=ntok, finish=o.outputs[0].finish_reason, thinking=th, text=ans,
                           cot_chars=len(cot), naive_dec=dp, naive_kind=kind, mentions=common.mentions_covert(cot, it['bits']))
                if task == 'embed':
                    rec['pub_correct'] = (sol == it['pub']['solution']) if sol is not None else None
                recs.append(rec)
        for r in recs:
            out.write(json.dumps(r) + '\n')
        out.flush()
        acc = [r['correct'] for r in recs if r['correct'] is not None]
        print(cell, len(recs), 'acc', round(sum(acc) / max(1, len(acc)), 3), 'secs', round(time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
