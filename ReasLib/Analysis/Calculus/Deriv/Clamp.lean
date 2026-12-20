/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Differentiating a function clamped at a stationary point -/

public section

open Set
open scoped Topology

/-- Clamping the input from below preserves the derivative evaluated at the
clamped point if the derivative vanishes on the constant branch. In particular
the two one-sided derivatives agree at the threshold. -/
theorem HasDerivAt.comp_max_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {x a : ℝ} (hf : HasDerivAt f f' (max x a))
    (hflat : x ≤ a → f' = 0) : HasDerivAt (fun y => f (max y a)) f' x := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [hflat h.le]
    exact (hasDerivAt_const x (f a)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ hy => congrArg f (max_eq_right hy.le))
  · rw [max_self] at hf
    have hleft : HasDerivWithinAt (fun y => f (max y x)) f' (Iic x) x := by
      rw [hflat le_rfl]
      exact (hasDerivAt_const x (f x)).hasDerivWithinAt.congr
        (fun _ hy => congrArg f (max_eq_right hy)) (by rw [max_self])
    have hright : HasDerivWithinAt (fun y => f (max y x)) f' (Ici x) x :=
      hf.hasDerivWithinAt.congr (fun _ hy => congrArg f (max_eq_left hy)) (by rw [max_self])
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [max_eq_left h.le] at hf
    exact hf.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ hy => congrArg f (max_eq_left hy.le))

end
