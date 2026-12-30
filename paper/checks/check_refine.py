"""One-grade hypothesis suffices for all levels, taking no same-color
assumption at the starting anchor. Table-free all-trees fixed-point oracle."""
from check import *

def check_refinement(X,Y):
    n=len(X[0])
    assert nested(Y)
    masks=all_masks(X,Y)
    for x in points(X):
        support=[reduce(and_, (t>>n for t in masks[i] if t & bit(x)), full(Y))
                 for i in grades(X)]
        finals=reduce(and_,support,color(Y,X[0][x]))
        for y in members(finals):
            if any(not class_images(X,i,x) <= class_images(Y,i,y) for i in grades(X)):
                finals &= ~bit(y)
        for initial in members(support[0]):
            assert Y[1][0][initial] & finals,(X,Y,x,initial)
            count['grade-one-only witnesses']+=1
            if X[0][x]!=Y[0][initial]:
                count['starting color differs']+=1
            if not (bit(initial)&finals):
                count['anchor must change']+=1
            if not nested(X):
                count['unrelated source preorders']+=1

def main():
    rng=Random(178)
    for h in range(1,4):
        pairs=structures(2,h)
        for X in pairs:
            for Y in pairs:
                if nested(Y): check_refinement(X,Y)
    n=3; h=3
    relations=preorders(n)
    good=[R for R in product(relations, repeat=h) if nested(((0,)*n,R))]
    for _ in range(3000):
        X=tuple(rng.choices(range(2),k=n)),tuple(rng.choices(relations,k=h))
        Y=tuple(rng.choices(range(2),k=n)),rng.choice(good)
        check_refinement(X,Y)
    for key,v in count.items(): print(key,v)
    print("PASS")
if __name__=="__main__": main()
