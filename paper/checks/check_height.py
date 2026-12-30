"""Refinement, height cutoff, and class-table checks complementing check.py."""
from check import *
from itertools import combinations

@cache
def class_height(X,i,a):
    return 1+max([class_height(X,i,b)
                for b in members(X[1][i][a]&~eq(X,i,a))]+[0])
@cache
def H(X):
    return max(class_height(X,i,a) for i in grades(X) for a in points(X))

@cache
def table(X,Y,i,x,y):
    # Recursion on source class and grade, as in the manuscript.
    C=eq(X,i,x)
    for d in members(Y[1][i][y]):
        D=eq(Y,i,d)
        if all(any(X[0][a]==Y[0][b] and
                   all(table(X,Y,j,a,b) for j in grades(X) if j>i)
                   for b in members(D)) for a in members(C)) and all(
                    table(X,Y,i,x1,d) for x1 in members(X[1][i][x]&~C)):
            return True
    return False

def check_table(X,Y):
    n=len(X[0])
    masks=all_masks(X,Y)
    for x in points(X):
        for i in grades(X):
            P=U(X,i,x)
            direct=template_support(Y,P)
            criterion=sum(bit(y) for y in points(Y) if table(X,Y,i,x,y))
            test=tree_support(Y,expand(P,H(Y)))
            alltrees=reduce(and_, (t>>n for t in masks[i] if t & bit(x)), full(Y))
            assert direct==criterion==test==alltrees,(X,Y,x,i)
            count['table and height comparisons']+=len(Y[0])

def main():
    rng=Random(178)
    for h in (1,2,3):
        pool=structures(2,h)
        for X in pool:
            for Y in pool:
                if h==3 and not nested(Y): continue
                check_table(X,Y)
                if h==3: check_pair(X,Y)
    for _ in range(500):
        n=3; h=3; relations=preorders(n)
        def rnd(): return tuple(rng.choices(range(3),k=n)),tuple(rng.choices(relations,k=h))
        X,Y=rnd(),rnd()
        check_pair(X,Y); check_table(X,Y)
        P=arbitrary_template(rng,0,h,2)
        assert tree_support(Y,expand(P,H(Y)))==template_support(Y,P)
        count['three-grade random templates']+=1
    for label,q in count.items(): print(label,q)
    print('PASS')
if __name__=='__main__': main()
