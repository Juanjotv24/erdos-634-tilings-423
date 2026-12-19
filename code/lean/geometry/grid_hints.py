"""Generate candidate anchors and geometric hints from the twenty-one grid traces."""
from grid_logic import *
from itertools import permutations
from functools import cache
D=2**72
A=(0,0);B=(141*D,0);C=(48*D,180*D)
outer=(A,C,B)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def scale(k,a):return k*a[0],k*a[1]
def div(a,k):
    assert a[0]%k==a[1]%k==0
    return a[0]//k,a[1]//k
def det(a,b):return a[0]*b[1]-a[1]*b[0]
@cache
def z(k):
    if k==3:return D,0
    if k==4:return 0,D
    r=1 if k<3 else -1
    return sub(div(z(k+r),4),z(k+2*r))
def key(tri):
    a,b,c=tri
    return min(tri,(b,c,a),(c,a,b))
def point(m,d):
    h,j,s,(x,y)=m
    p=scale(D//d,(x,y))
    q=add(p,scale(s*(4 if h else 16),z(j)))
    r=sub(p,scale(s*(16 if h else 4),z(j+3)))
    assert det(sub(q,p),sub(r,p))==60*D*D
    return p,q,r
def edges(t):return zip(t,t[1:]+t[:1])
def candidates(p,v,at_end):
    for k,i,j in permutations((4,15,16)):
        for sign in (-1,1):
            d=scale(sign,v)
            a=sub(p,scale(k,d)) if at_end else p
            b=add(a,scale(k,d))
            x,y=d
            c=add(a,div(add(scale(k*k+i*i-j*j,d),(-15*x-120*y,120*x+15*y)),2*k))
            assert det(sub(b,a),sub(c,a))==60*D*D
            yield a,b,c
def overlap(s,t):
    return all(any(det(sub(b,a),sub(p,a))>0 for p in v) for u,v in [(s,t),(t,s)] for a,b in edges(u))
def legal(i):return i>=0 and 15*((-i)%4)<=i
def causes(u,t):
    for x,y in t:
        if y<0 or 180*x<48*y or 180*x+93*y>180*141*D:return 1
    for x,y in t:
        if y==0:
            if x%D:return 2
            s=x//D
            if s<=u: ok=legal(s) and legal(u-s)
            elif s>=u+64: ok=legal(s-u-64) and legal(141-s)
            else:ok=(s-u)%16==0
            if not ok:return 3
    for (x,y),(X,Y) in edges(t):
        if y==Y==0 and not (X<=u*D or x>=(u+64)*D or (X-x==16*D and x>=u*D and X<=(u+64)*D)):return 4
    for x,y in t:
        if 180*x==48*y or 180*x+93*y==180*141*D:
            a,r=divmod(16*y,15*D)
            if r:return 5
            if not (legal(a) and legal(192-a)):return 6
    return 99
def support(t):
    for i,(p,q) in enumerate(edges(t)):
        v=sub(q,p)
        for k in (4,15,16,141,192):
            x,y=v
            if 4*x*x+x*y+4*y*y==4*(k*D)**2:break
        else:raise ValueError(v)
        d=div(v,k)
        for end in (False,True):
            yield i,end,k,(q if end else p),d
def find(u,t,ps):
    answers=[]
    for i,end,k,p,d in support(t):
        if any(p==r and e!=end and det(d,v)==0 for _,e,_,r,v in support(outer)):continue
        miss=[]
        for w in candidates(p,d,not end):
            if key(w) in ps:continue
            if t!=outer and overlap(t,w):continue
            miss.append(causes(u,w))
        answers.append((max(miss,default=0),i,end,k))
    return min(answers)
def info(u):
    d,m,c,p=read(u)
    T=[None,outer]+[point(x,d) for x in m[2:]]
    return T,c
def hints(u):
    T,c=info(u)
    for r in c:
        pos={key(T[i]) for i in r if i>0}
        neg=[-i for i in r if i<0]
        if len(neg)==1:
            yield find(u,T[neg[0]],pos)
        elif len(neg)==2:
            assert overlap(*(T[i] for i in neg)) and len(r)==2
            yield None
        else:
            yield None
if __name__=="__main__":
    from collections import Counter
    for u in origins:print(u,Counter(h[0] for h in hints(u) if h))
