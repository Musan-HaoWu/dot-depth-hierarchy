import DotDepth

/-! Inspect the type required at the public endpoint independently of the local shorthand. -/

example : ∀ k, AtlasA.Recursive fun x =>
    ∃ (a n : Nat) (D : AtlasA.DFA a n),
      0 < a ∧ x = D.code ∧ AtlasA.dotDepth k D.accepts :=
  TCS500.Atlas.TCS6561

#print TCS500.Atlas.TCS6561
#print AtlasA.TCS6561
#print AtlasA.dotDepth
#print AtlasA.Recursive
#print axioms TreeCertificate.Verdict.all_membership
#print axioms TreeCertificate.Target.all_codes
#print axioms TreeCertificate.AtlasMachine.compile
#print axioms TCS500.Atlas.TCS6561
