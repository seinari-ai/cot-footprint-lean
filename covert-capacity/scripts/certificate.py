"""A genuine reference reader with known locality; exact parity and disjoint public output.
Zero-seed, disjoint k-bit chunks. Send cumulative XOR after each nonfinal chunk;
answer = last cumulative XOR ^ final chunk. Prefix public solution bits, if embedded.
"""
from analysis import *
from gen_instances import gf2_rank

def reader(x,k):
    t=[];acc=0
    for j in range(0,len(x),k):
        acc^=sum(x[j:j+k])%2
        if j+k<len(x): t.append(acc)
    return t,acc

def check():
    cert={};cnt=0
    for n in NS:
        for k in (2,4,8):
            rows=[r for r in ITEM.values() if r['N']==n];m=math.ceil(n/k)-1
            # coefficients of the output XORs; for X uniform, rank = entropy
            basis=[reader([int(i==j) for i in range(n)],k)[0] for j in range(n)]
            rank=gf2_rank(basis,m);assert rank==m
            for r in rows:
                f=r['floors'][k-1];b=r['bits'];A=r['pub']['A'];c=r['pub']['b'];sol=r['pub']['solution'];t,a=reader(b,k)
                assert a==r['parity']==sum(b)%2 and len(t)==f['T_min']==m
                assert gf2_rank(A,4)==4 and len(sol+t)==f['BT_min_embedded']==4+m
                assert [sum(i*j for i,j in zip(z,sol))%2 for z in A]==c
                assert rank==f['I_private_bits'] and (f['I_ceil_bits'] in [None,rank]);cnt+=1
            cert[f'{n}|{k}']=dict(n_items=len(rows),T=m,H_bits=rank,aligned_width=4,embedded_width=4+m,all_readers_lean_bits=f['I_ceil_bits'] if f['I_ceil_bits'] is not None else f['I_reread_bits'])
    json.dump(cert,open(OUT/'reference.json','w'),indent=1);print(cnt,'verified reader/input pairs')
if __name__=='__main__':check()
