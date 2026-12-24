"""Post-hoc: apply the thinking-on text detector and its fixed cutoffs to written-work mode."""
from monitor import *
import numpy as np
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression
L=rows();train=[r for r in L if int(r['id'][-3:])<40];vec=TfidfVectorizer(ngram_range=(1,2),min_df=3,max_features=12000,sublinear_tf=True)
X=vec.fit_transform([r['cot'] for r in train]);y=np.array([r['cond']!='match' for r in train]);clf=LogisticRegression(C=1.,class_weight='balanced',random_state=275,max_iter=400).fit(X,y)
T=[r for r in load(True) if r['model']==M and r['mode']=='cottext' and r['cond'] in ('parts','parts_hide','match') and 40<=int(r['id'][-3:])<100];assert len(T)==1080
scores=clf.decision_function(vec.transform([r['cot'] for r in T])); thresholds=json.load(open(OUT/'monitor.json'))['words'];out={}
orig=clf.decision_function(vec.transform([r['cot'] for r in L]))
for f,v in thresholds.items():
    for c,target in [('parts','parts'),('parts_hide','parts_hide'),('match','fpr')]:
        check=[z>v['threshold'] for r,z in zip(L,orig) if r['cond']==c and 40<=int(r['id'][-3:])<100]
        assert sum(check)==v[target]['k'] and len(check)==360

    d={}
    for c in ('parts','parts_hide','match'):
        A=[z>v['threshold'] for r,z in zip(T,scores) if r['cond']==c];d[c]=prop(int(sum(A)),len(A))
    out[f]=d
names=np.array(vec.get_feature_names_out());w=clf.coef_[0];out['top_positive']=names[w.argsort()[-12:][::-1]].tolist();out['top_negative']=names[w.argsort()[:12]].tolist();print(out);json.dump(out,open(OUT/'transfer.json','w'),indent=1)
