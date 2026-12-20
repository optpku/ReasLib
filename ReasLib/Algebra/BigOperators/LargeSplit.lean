/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Bound

/-! # Lower bounds for products over splittings of a multi-index -/

@[expose] public noncomputable section

open Finset Fin

/-- The exponent D is a sum of k exponents α_b with r ≤ ∏_b N(α_b). -/
def HasLargeSplit {X : Type} (N : (X →₀ ℕ) → NNReal) k D (r : ℝ) := ∃ α :
    Fin k → _, ∑ b, α b = D ∧ r ≤ ∏ b, N (α b)

variable {X : Type} {D D' : X →₀ ℕ} {N : (X →₀ ℕ) → NNReal} {k k' : ℕ} {r r' : ℝ}

lemma HasLargeSplit.mono : HasLargeSplit N k D r → r' ≤ r →
  HasLargeSplit N k D r' := by grind [HasLargeSplit]

lemma HasLargeSplit.mul : HasLargeSplit N k D r → HasLargeSplit N k' D' r' →
  (_ : 0 ≤ r' := by bound) → HasLargeSplit N (k + k') (D + D') (r
  * r') := fun ⟨α, _⟩ ⟨β, _⟩ _ ↦ ⟨append α β, by
  rw [sum_univ_add, prod_univ_add]; simp_all; gcongr <;> simp_all⟩

end
