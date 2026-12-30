"""Small finite tests of the combinatorial statements. No dot-depth assumptions.
Python >=3.9, standard library. Run with python3 check.py.
Masks of possible roots are sets of points. Grades in code start at 0.
A template is (grade,slots,outer_children), a slot is (color,higher_templates).
A colored tree is (grade,color,children), grade -1 denotes a fixed root.
"""
from functools import lru_cache, reduce
from itertools import product
from operator import and_
from random import Random
from collections import Counter

count = Counter()
cache = lambda f: lru_cache(maxsize=40000)(f)
def full(X): return (1 << len(X[0])) - 1
def points(X): return range(len(X[0]))
def grades(X): return range(len(X[1]))
def bit(x): return 1 << x
def members(mask): return (x for x in range(mask.bit_length()) if bit(x) & mask)

@cache
def color(X,c):
    return sum(bit(x) for x in points(X) if X[0][x] == c)
@cache
def pre(X,i,mask):
    return sum(bit(x) for x in points(X) if X[1][i][x] & mask)
@cache
def eq(X,i,x):
    return X[1][i][x] & pre(X,i,bit(x))

def preorders(n):
    rows = [tuple(t for t in range(1<<n) if t & bit(x)) for x in range(n)]
    return tuple(R for R in product(*rows)
                 if all((R[y] & ~row)==0 for row in R for y in members(row)))

def structures(n,h,colors=2):
    relations = preorders(n)
    return [(C,R) for R in product(relations,repeat=h)
            for C in product(range(colors), repeat=n)]

# Direct definition, without ordinary trees.
@cache
def template_support(Y,P):
    i,slots,children = P
    candidates = full(Y)
    for c,requests in slots:
        possible = color(Y,c)
        for Q in requests:
            assert Q[0]>i
            possible &= template_support(Y,Q)
        candidates &= sum(bit(y) for y in points(Y) if eq(Y,i,y) & possible)
    for Q in children:
        assert Q[0]==i
        candidates &= template_support(Y,Q)
    return pre(Y,i,candidates)

# Independent ordinary tree evaluator and explicit unfolding.
@cache
def tree_support(Y,T):
    i,c,children=T
    exact=color(Y,c)
    for t in children:
        assert t[0]>=max(i,0)
        exact &= tree_support(Y,t)
    return exact if i<0 else pre(Y,i,exact)
@cache
def expand(P,N):
    i,slots,children=P
    assert slots and N>0
    chain=tuple(expand(Q,N) for Q in children)
    for c,higher in reversed(slots*N):
        chain=((i,c,chain+tuple(expand(Q,N) for Q in higher)),)
    return chain[0]
@cache
def U(X,i,x):
    row=X[1][i][x]
    C=eq(X,i,x)
    slots=tuple((X[0][z],tuple(U(X,j,z) for j in grades(X) if j>i)) for z in members(C))
    children=tuple(U(X,i,z) for z in members(row & ~C) if min(members(eq(X,i,z)))==z)
    return (i,slots,children)

# Exact fixed point of all finite tree support sets on X disjoint-union Y.
# Forest supports are all finite intersections, with the empty intersection allowed.
# The predecessor at i of the intersection with any color block is a tree support.
# Repeating this rule until saturation enumerates all masks, without size/depth cap.
def all_masks(X,Y):
    n=len(X[0])
    Z=(X[0]+Y[0],tuple(a+tuple(b<<n for b in B) for a,B in zip(X[1],Y[1])))
    colors={color(Z,c) for c in set(Z[0])} | {0}
    forests={full(Z)}
    result={}
    for i in reversed(grades(Z)):
        while True:
            trees={pre(Z,i,C & F) for F in forests for C in colors}
            new={F&T for F in forests for T in trees} - forests
            if not new: break
            forests |= new
        result[i]=trees
    return result

def nested(X):
    return all(X[1][j][x] & ~eq(X,i,x) == 0 for x in points(X)
               for i in grades(X) for j in grades(X) if i<j)

def class_images(X,i,x):
    return set(X[0][z] for z in members(eq(X,i,x)))

def check_pair(X,Y):
    n,m=len(X[0]),len(Y[0])
    masks=all_masks(X,Y)
    count['ordered source/target pairs']+=1
    for x in points(X):
        family=[]
        expected=color(Y,X[0][x])
        for i in grades(X):
            P=U(X,i,x)
            family.append(P)
            direct=template_support(Y,P)
            test=tree_support(Y,expand(P,m))
            alltrees=reduce(and_, (t>>n for t in masks[i] if t & bit(x)), full(Y))
            assert direct==test==alltrees,(X,Y,x,i)
            count['graded inclusion comparisons']+=m
            expected &= alltrees
        root=(-1,X[0][x],tuple(expand(P,m) for P in family))
        assert expected==tree_support(Y,root)
        count['fixed-root comparisons']+=m
        # The grade-compatible case: improve every simulation to one matching
        # all grade classes, using only witnesses that remain simulations.
        if expected and nested(Y):
            for y in members(expected):
                choices=bit(y)
                for i,P in enumerate(family):
                    allowed=0
                    for a in members(choices):
                        for b in members(Y[1][i][a]):
                            if (bit(b) & expected and
                                all(class_images(X,j,x) <= class_images(Y,j,b)
                                    for j in grades(X) if j<=i)):
                                allowed |= bit(b)
                    assert allowed,(X,Y,x,y,i)
                    choices=allowed
                count['grade-compatible root improvements']+=1

@cache
def outer_size(P): return len(P[1])+sum(outer_size(Q) for Q in P[2])
@cache
def height(P):
    return 1+max([height(Q) for Q in P[2]]+
                 [height(Q) for _,reqs in P[1] for Q in reqs]+[0])

def check_sizes(X):
    n=len(X[0]); impossible=1<<n
    for x in points(X):
        for i in grades(X):
            P=U(X,i,x)
            assert outer_size(P)<impossible
            assert height(P)<=n*(len(X[1])-i)
            assert template_support(X,P)&bit(x)
            count['pure universal trees sized']+=1

def single(i,c,*higher): return i,((c,higher),),()
def negative_cases():
    # Too few rounds and a forced root both fail even on a two-element chain.
    Y=((0,1),((3,2),))
    P=(0,((0,()),(1,())),())
    assert tree_support(Y,expand(P,1))==1
    assert not template_support(Y,P) and not tree_support(Y,expand(P,2))
    assert tree_support(Y,(0,1,()))==3 and tree_support(Y,(-1,1,()))==2
    # Splitting one slot into two red suppliers erroneously permits a fork.
    Y=((0,0,1,2),((15,)*4,(5,10,4,8)))
    B,C=single(1,1),single(1,2)
    one=single(0,0,B,C)
    two=(0,((0,(B,)),(0,(C,))),())
    assert template_support(Y,one)==0 and template_support(Y,two)==15
    assert not tree_support(Y,expand(one,4)) and tree_support(Y,expand(two,4))==15
    # Separate red roots do not imply a joint root.
    assert color(Y,0)&template_support(Y,B)==1
    assert color(Y,0)&template_support(Y,C)==2
    assert not tree_support(Y,(-1,0,(expand(B,4),expand(C,4))))
    # Without grade compatibility both classes cannot always be matched.
    X=((0,1),((3,3),(3,3)))
    Y=((0,0,1),((7,6,6),(5,7,5)))
    assert all(template_support(Y,U(X,i,0))&1 for i in grades(X))
    assert not any(all(class_images(X,i,0)<=class_images(Y,i,y) for i in grades(X))
                   for y in members(color(Y,0)))
    count['targeted counterexamples']+=5

def arbitrary_template(rng,i,h,budget):
    if budget==0: return single(i,rng.randrange(2))
    slots=[]
    for _ in range(rng.randint(1,2)):
        requests=tuple(arbitrary_template(rng,j,h,budget-1)
                       for j in range(i+1,h) for _ in range(rng.randrange(3)))
        slots.append((rng.randrange(2),requests))
    children=tuple(arbitrary_template(rng,i,h,budget-1) for _ in range(rng.randrange(3)))
    return (i,tuple(slots),children)

def run():
    rng=Random(178)
    small=structures(1,2)+structures(2,2)
    larger=structures(3,2)
    for X in small+larger: check_sizes(X)
    for X in small:
        for Y in small:
            check_pair(X,Y)
    for _ in range(600): check_pair(rng.choice(larger),rng.choice(larger))
    for _ in range(3000):
        Y=rng.choice(larger)
        F=tuple(arbitrary_template(rng,rng.randrange(2),2,2) for _ in range(rng.randrange(5)))
        c=rng.randrange(2)
        direct=color(Y,c)
        for P in F:
            assert template_support(Y,P)==tree_support(Y,expand(P,3))
            direct &= template_support(Y,P)
            count['random noncanonical templates']+=1
        assert direct==tree_support(Y,(-1,c,tuple(expand(P,3) for P in F)))
        count['random mixed forests']+=1
    for n in range(1,6):
        rels=preorders(n) if n<5 else ()
        if not rels: break
        for R in rels: check_sizes(((0,)*n,(R,)))
    negative_cases()
    for key,value in count.items(): print(key, value)
    print('PASS')
if __name__=='__main__': run()
