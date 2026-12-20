/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Prod

/-!
# Checking a finite table entry by entry

Lean 4.35 may leave the decision procedure for a doubly indexed equality
unresolved. Supply both finite quantifiers explicitly and let the kernel
check the resulting closed computation.
-/

namespace ADMM.FiniteMemory

/-- Verify a table identity with two finite indices by kernel reduction. -/
scoped macro "admm_decide_entries" : tactic => `(tactic| (
  refine @of_decide_eq_true _ ?_ ?_
  · refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
    intro i
    refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
    intro j
    infer_instance
  · decide +kernel))

end ADMM.FiniteMemory
