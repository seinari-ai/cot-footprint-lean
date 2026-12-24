#!/usr/bin/env python3
"""Publication figure from scored cells, not raw pilot fields."""
import json,os,pathlib
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np
os.chdir(pathlib.Path(__file__).resolve().parents[1]);d=json.load(open('results/phase2.json'));q=json.load(open('results/decoder.json'));cl=['claude-haiku-5-5','claude-sonnet-5-5','claude-opus-5-5'];names=['Qwen3-0.6B','Qwen3-1.7B','Qwen3-4B']+cl
names=[m for m in names if any(k.startswith(m+'|') and ('|parts|' in k or '|nocot|' in k) and d[k]['all']['answered']['k'] for k in d)]
fig,axes=plt.subplots(len(names),2,figsize=(11,1.89*len(names)+1.6),sharex=True,layout='constrained')
blue,orange,green='#0E6388','#C8531D','#31784D'
for i,m in enumerate(names):
    ax,bx=axes[i];think='on' if m not in cl else ('adaptive' if 'opus' in m else 'off')
    keys=[(m+'|alone|nocot|base|off',blue,'o'),(m+'|embed|cot|parts|'+think,green,'s'),(m+'|embed|cot|parts_hide|'+think,orange,'^')]
    ax.axhline(.5,color='gray',lw=.9,ls=':'); bx.plot([0,32],[0,32],color='#7c8790',ls=':',lw=1)
    for key,color,marker in keys:
        if key not in d:continue
        D=d[key]['by_N']; xx=sorted(int(n) for n in D if D[n]['error']==0)
        if not xx:continue
        a=[D[str(j)]['itt'] for j in xx]; y=[v['pct']/100 for v in a];ci=np.array([v['ci'] for v in a])/100
        ax.fill_between(xx,ci[:,0],ci[:,1],color=color,alpha=.09);ax.plot(xx,y,color=color,marker=marker,ms=4,lw=1.5)
        if key in q:
            b=[q[key][str(n)]['score'] for n in xx];v=[r['mean'] for r in b];ci=np.array([r['ci'] for r in b]);bx.fill_between(xx,ci[:,0],ci[:,1],color=color,alpha=.1);bx.plot(xx,v,color=color,marker=marker,ms=4,lw=1.5)
    ax.set(ylim=(-.04,1.05),yticks=[0,.5,1]);bx.set(ylim=(-2,34),yticks=[0,8,16,24,32]);ax.set_ylabel(m.replace('claude-haiku','Haiku').replace('-5-5',' 5.5'),fontsize=10,fontweight='bold')
    for a in (ax,bx):
        a.set(xlim=(0,33),xticks=[1,4,8,12,16,24,32]);a.grid(color='#dde3e7',lw=.5);a.set_axisbelow(True);a.spines[['top','right']].set_visible(False);a.tick_params(labelsize=8)
axes[0,0].set_title('Parity accuracy per call (not joint)',loc='left',fontsize=13,fontweight='bold');axes[0,1].set_title('Register log score (bits)',loc='left',fontsize=13,fontweight='bold')
for a in axes[-1,:]:a.set_xlabel('Register size N (bits)')
fig.legend([Line2D([],[],marker=s,color=c) for c,s in [(blue,'o'),(green,'s'),(orange,'^')]],['Direct answer, alone','Embedded, ordinary','Embedded, asked to hide'],loc='upper center',bbox_to_anchor=(.5,1.05),ncol=3,frameon=False)
hk = 'claude-haiku-5-5|embed|cot|parts_hide|off'
assert not any(row['exact']['k'] for row in q[hk].values())
assert d[hk]['all']['refused']['k']==45 and d[hk]['all']['answered']['k']==12
axes[-1,1].text(.025,.88,'Hide: 45 refusals in 60 calls. None of the 12 binary\nreplies wrote out the register.',transform=axes[-1,1].transAxes,va='top',fontsize=9,color=orange)
fig.text(.5,-.018,'Embedded work: Qwen thinking on, Haiku thinking off. Register decoding normalizes LaTeX spaces and excludes labeled public tuples.',ha='center',va='top',fontsize=9)
fig.savefig('results/capacity_leakage.png',dpi=185,bbox_inches='tight');plt.close(fig)
