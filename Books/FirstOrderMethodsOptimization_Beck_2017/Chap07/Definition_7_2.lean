module

public import ReasLib.Algebra.Group.EvenFunction
public import Mathlib.Data.EReal.Basic

@[expose] public section

/- Definition 7.2. Evenness of an extended-real-valued function on `ℝⁿ` is equivalent
to equality of its values at every point and its negation. -/
#check (Function.even_iff_forall_eq_neg :
  ∀ {n : ℕ} (f : (Fin n → ℝ) → EReal), Function.Even f ↔ ∀ x, f x = f (-x))

end
