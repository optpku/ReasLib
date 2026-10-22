module

public import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau

universe u

/-
Theorem 4.2 (Theorem 4.8)
-/
#check (biconjugate_function_eq_self_of_proper_closed_convex :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), IsProperExtendedRealFunction f →
      LowerSemicontinuous f → is_convex_function f →
    biconjugate_function f = f)
