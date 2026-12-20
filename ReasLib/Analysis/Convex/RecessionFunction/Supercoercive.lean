/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Analysis.Convex.RecessionFunction.Calculus
public import ReasLib.Analysis.Normed.Coercive

/-!
# Recession function of a supercoercive function

A supercoercive proper lower semicontinuous convex function on a real
Hilbert space grows faster than the norm at infinity. Its recession
function is the extended-real indicator of the origin, with value zero
at zero and positive infinity in every nonzero direction.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 9.
-/

public section

universe u

namespace ERealFunction

/-- The recession function of a supercoercive member of `Γ₀(H)` on a real Hilbert space is
the extended-real indicator of the singleton `{0}`: it is zero at the origin and `+∞`
in every nonzero direction. -/
theorem recession_eq_indicator_zero_of_supercoercive
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (hsuper : Supercoercive f.asEReal) :
    (fun y : H ↦ (recession f hf.2.nonempty y : EReal)) =
      Set.indicator ({(0 : H)}ᶜ) (fun _ : H ↦ (⊤ : EReal)) := by
  rcases hf.2.nonempty with ⟨x, hx⟩
  funext y
  by_cases hy : y = 0
  · subst y
    rw [recession_zero f hf.2.nonempty]
    simp
  · have hrec : (recession f hf.2.nonempty y : EReal) = ⊤ :=
      tendsto_nhds_unique
        (tendsto_scaled_ray_values_to_recessionFunction f hf hx y)
        (Supercoercive.tendsto_scaled_ray hsuper x hy)
    rw [hrec]
    simp [hy]

end ERealFunction
