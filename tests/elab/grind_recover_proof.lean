/-!
Check that `grind` can return an independent proof of the goal, including under
binders, while keeping a contradiction that actually uses the negated goal.
-/

theorem grind_direct (f : α → α) (x : α) (h : f x = x) : f (f x) = x := by
  grind

/-- info: 'grind_direct' does not depend on any axioms -/
#guard_msgs in
#print axioms grind_direct

theorem grind_under_binders (f : α → α) : ∀ x, f x = x → f (f x) = x := by
  grind -abstractProof

/-- info: 'grind_under_binders' does not depend on any axioms -/
#guard_msgs in
#print axioms grind_under_binders

theorem grind_classical (P : Prop) : P ∨ ¬P := by
  grind

/-- info: 'grind_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grind_classical
