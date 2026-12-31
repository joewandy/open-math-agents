"""Independent Python proof of the three windows. No trace, floating point or C++ imports.
Recompute upper order statistics and backtrack over unordered residual capacities.
"""
B=560000
D=min((1923600-2*B)//3,(490313600-624*B)//551)
T=D+923600-2*B
assert 256*19152875==4903136000
assert 3*D+2*B<=1923600 and 551*D+624*B<=490313600
assert T>0 and 11*T>=B

def fits(p,capacity):
    if not p:return True
    a,b,c=capacity
    y,*q=p
    for x in set(capacity):
        if x>=y:
            u=[a,b,c]
            u.remove(x)
            if fits(q,(*u,x-y)):return True
    return False

def whole(low,high,cap):
    l=list(low)
    h=list(high)
    for j in range(6,-1,-1):l[j]=max(l[j+1],l[j])
    for i in range(0,8,2):
        if sum(l[:i])+3*l[i]>B:return 1
        h[i]=min(h[i],*( (B-sum(l[:j])+2+i-j)//(3+i-j) for j in range(i+1)))
    for i in range(1,8):h[i]=min(h[i],h[i-1])
    if any(a>b for a,b in zip(l,h)):return 1
    if fits([x for x in h if x>T],cap):return 1
    w,j=max((b-a,-i) for i,(a,b) in enumerate(zip(l,h)) if b>T)
    assert w>1,(cap,l,h)
    j=-j
    c=l[j]+w//2
    return 1+whole(l,h[:j]+[c]+h[j+1:],cap)+whole(l[:j]+[c]+l[j+1:],h,cap)

print("b d slack in millionths",B,D,T)
for a,b in ((36000,83500),(98500,176500),(187000,241000)):
    assert (b-a)%500==0
    counts=[whole([0]*8,[B]*8,(w,D,923600-B-(w+500))) for w in range(a,b,500)]
    print(a,b,"boxes",len(counts),"nodes",sum(counts),"max",max(counts),flush=True)
