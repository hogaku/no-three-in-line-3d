"""Check if a uniform fractional 23-point layer is possible.
Run in this directory. All integer and incidence checks use standard Python.
Use --search with the samples from near.cpp to build a certificate (NumPy).
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import sys

def index(i):
    x, y = i % 12, i // 12
    a, b = sorted((min(x, 11-x), min(y, 11-y)))
    return b*(b+1)//2 + a

def profile(pts):
    p=[0]*21
    for i in pts:
        p[index(i)]+=1
    return tuple(p)

goal=[23*k for k in profile(range(144))]

def search():
    import numpy as np
    samples={}
    for row in Path('near_sample.txt').read_text().splitlines():
        pts=tuple(map(int,row.split()))
        if len(pts)==23:
            samples[profile(pts)]=pts
    for row in Path('../../results/full-12.txt').read_text().splitlines()[::5]:
        pts=tuple(12*y+x for y in range(12) for x in range(12) if (int(row[3*y:3*y+3],16)>>x)&1)
        for k in range(24):
            q=pts[:k]+pts[k+1:]
            samples[profile(q)]=q
    A=np.concatenate([np.eye(21),np.array(list(samples))],axis=0)
    c=np.r_[np.ones(21),np.zeros(len(samples))]
    basis=np.arange(21)
    for it in range(10000):
        inv=np.linalg.inv(A[basis].T)
        x=inv@goal
        dual=c[basis]@inv
        rc=c-A@dual
        j=np.argmin(rc)
        if rc[j]>-1e-8:break
        v=inv@A[j]
        k=np.argmin(np.where(v>1e-9,np.maximum(0,x)/np.maximum(1e-10,v),np.inf))
        basis[k]=j
    print('patterns',len(samples),'iterations',it,'residual',c[basis]@x)
    if c[basis]@x>1e-7:
        print(dual)
        return False
    B=[[F(int(a)) for a in r] for r in np.c_[A[basis].T,goal]]
    for i in range(21):
        j=next(j for j in range(i,21) if B[j][i])
        B[i],B[j]=B[j],B[i]
        B[i]=[v/B[i][i] for v in B[i]]
        for j in range(21):
            if i!=j:B[j]=[a-b*B[j][i] for a,b in zip(B[j],B[i])]
    points=list(samples.values())
    with Path('uniform23.txt').open('w') as fd:
        for i,k in enumerate(basis):
            w=B[i][-1]
            if not w:continue
            assert k>=21 and w>0
            print(w/144,*points[k-21],file=fd)
    return True

def check():
    total=F(0)
    weights=[F(0)]*144
    planes=0
    for row in Path('uniform23.txt').read_text().splitlines():
        coeff,*vals=row.split()
        w=F(coeff)
        pts=[int(i) for i in vals]
        if w<=0 or len(pts)!=23 or len(set(pts))!=23 or min(pts)<0 or max(pts)>=144:
            raise ValueError('Malformed plane')
        for op in range(8):
            board=[]
            for i in pts:
                x,y=i%12,i//12
                if op&1:x,y=y,x
                if op&2:x=11-x
                if op&4:y=11-y
                board.append((x,y))
                weights[12*y+x]+=w/8
            if len(set(board))!=23:
                raise ValueError('Duplicate cell in transformed board')
            for (a,b),(c,d),(e,f) in combinations(board,3):
                if (a-c)*(b-f)==(a-e)*(b-d):
                    raise ValueError('Collinear triple')
            total+=w/8
            planes+=1
    if total!=1 or any(w!=F(23,144) for w in weights):
        raise ValueError('Nonuniform probability')
    print(f'PASS {planes} planes, total probability 1, all 144 marginals equal 23/144')
    print(f'Fractional objective over 12x12x12 = {12**3*weights[0]}')

if __name__=='__main__':
    if '--search' not in sys.argv or search():check()
