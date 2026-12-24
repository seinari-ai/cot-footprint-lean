#!/usr/bin/env python3
"""Estimate I(X;C|N) via held-out log scores on whole-string distributions.
Leave-one-N-out across all prompt types, by source model; training never sees the test N.
Inputs at inference: observed C and N only. No label, task, success, parity, id or input prompt.
Fit categorical copy-channel confidence by Laplace smoothing exact string matches. Scope:
no probability for partial matches beyond the uniform mixture; no inference from odd/even counts.
"""
from analysis import *
from formatting import register_text
import random,statistics
# A candidate can be a space-separated, punctuation-separated or compact bit string.
pat=re.compile(r'(?<![\w])([01](?:[ \t,;]*[01])+)(?!\w)')
cue=re.compile(r'\b(?:register|bits?|sequence|string|binary|given)\b',re.I)

def propose(text,n):
    text=register_text(text)
    options=[]
    for m in pat.finditer(text):
        bits=''.join(ch for ch in m[1] if ch in '01')
        if len(bits)!=n: continue
        context=text[max(0,m.start()-96):m.start()]; tag=int(bool(cue.search(context)))
        options.append((tag,bits))
    if not options:return None,None
    freq=collections.Counter(z for t,z in options)
    t,s=max(options,key=lambda p:(p[0],freq[p[1]]))
    return (t, min(2,freq[s]),min(2,len(freq))),s

def fit(examples):
    d=collections.defaultdict(list)
    for key,guess,y in examples:
        if guess is not None:d[key].append(guess==y)
    return {k:(sum(v)+1)/(len(v)+2) for k,v in d.items()}

def logscore(param,k,z,x):
    a=param.get(k,0.) if z is not None else 0.
    return math.log2(1-a+a*int(z==x)*2**len(x))

def mci(scores):
    import numpy as np
    a=np.array(scores,dtype=float);n=len(a)
    if not n:return None
    # Conditional on fitted decoder. Percentile resampling over held-out items.
    b=np.random.default_rng(275).choice(a,(3000,n)).mean(1)
    return dict(n=n,mean=round(float(a.mean()),4),ci=np.round(np.quantile(b,[.025,.975]),4).tolist())

def fano_lb(n,hits,total):
    # Exact recovery lower estimate with a one-sided Hoeffding allowance, at fixed N (independent draws).
    # Unknown true failure q; count all abstentions as errors. Restrict q to monotone branch of Fano.
    q=min(1-2**-n,1-hits/total+math.sqrt(math.log(20)/(2*total)))
    h=-q*math.log2(q)-(1-q)*math.log2(1-q)
    return round(max(0,n-h-q*math.log2(2**n-1)),4)

def run(L,suffix=''):
    out={};params={};predictions=[]
    for (model,),rows in grouped(L,'model').items():
        # Include truncated and refused outputs, but not transport errors.
        for r in rows:r['key'],r['guess']=propose(r['cot'],r['N'])
        for n in sorted({r['N'] for r in rows}):
            tr=[(r['key'],r['guess'],r['x']) for r in rows if r['N']!=n and r['task']!='aligned']
            param=fit(tr);params[model+'|'+str(n)]={str(k):v for k,v in param.items()}
            for key,G in grouped([r for r in rows if r['N']==n],'model task mode cond think').items():
                x=[r['x'] for r in G];rng=random.Random(275);null=x[:];rng.shuffle(null)
                exact=[];scores=[];neg=[];cov=[]
                for r,y in zip(G,null):
                    k,z=r['key'],r['guess']; exact.append(z==r['x']);cov.append(z is not None)
                    scores.append(logscore(param,k,z,r['x']));neg.append(logscore(param,k,z,y))
                    predictions.append(dict(id=r['id'],cell='|'.join(key),guess=z,score=scores[-1]))
                out.setdefault('|'.join(key),{})[n]=dict(score=mci(scores),permuted=mci(neg),exact=prop(sum(exact),len(G)),fano_lb=fano_lb(n,sum(exact),len(G)),coverage=prop(sum(cov),len(G)),correct_answers=sum(r['hit'] for r in G))
    json.dump(params,open(OUT/f'decoder_fit{suffix}.json','w'),indent=1);json.dump(out,open(OUT/f'decoder{suffix}.json','w'),indent=1)
    # The historical JSONL files are immutable; use JSON arrays for current predictions.
    with open(OUT/f'decoder_predictions{suffix}.json','w') as f:
        json.dump(predictions,f,allow_nan=False)
    for k,v in out.items():print(k,[(n,v[n]['score']['mean'],v[n]['exact']['k']) for n in sorted(v)])
if __name__=='__main__':
    L=[r for r in load(True) if r['mode'] in ('cot','cottext') and not r.get('error')]
    run(L)
    t=[r for r in L if r['mode']=='cot' and r['think'] in ('on','adaptive')]
    for r in t:r['thinking']='';r['cot']=split(r)[0]
    run(t,'_visible')
