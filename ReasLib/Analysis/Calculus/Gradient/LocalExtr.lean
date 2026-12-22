/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Optimality
public import Mathlib.Analysis.Convex.Basic

/-!
# First-order conditions at local minima

At an unconstrained local minimum on a real Hilbert space, the gradient is zero
under Mathlib's totalized convention. At a differentiable local minimum on a convex
set, the gradient has nonnegative inner product with every displacement to another
feasible point. The same inequality holds for a vector representing a within-set
Fréchet derivative at a minimizer, since feasible displacements lie in the positive
tangent cone.
-/

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At a feasible local minimizer `fStar` of a real-valued function `J` on a convex set
`C` in a real Hilbert space, the gradient has nonnegative inner product with every feasible
displacement `f - fStar` with `f ∈ C`, provided `J` is Fréchet differentiable at `fStar`. -/
theorem IsLocalMinOn.inner_gradient_sub_nonneg (J : H → ℝ) {C : Set H} {fStar f : H}
    (hC_convex : Convex ℝ C) (hfStar : fStar ∈ C)
    (hmin : IsLocalMinOn J C fStar) (hJ : DifferentiableAt ℝ J fStar) (hf : f ∈ C) :
    0 ≤ inner ℝ (gradient J fStar) (f - fStar) := by
  have h_tangent : f - fStar ∈ posTangentConeAt C fStar :=
    sub_mem_posTangentConeAt_of_segment_subset (hC_convex.segment_subset hfStar hf)
  have h_nonneg : 0 ≤ (fderiv ℝ J fStar) (f - fStar) :=
    hmin.hasFDerivWithinAt_nonneg hJ.hasFDerivAt.hasFDerivWithinAt h_tangent
  rw [hJ.hasGradientAt.fderiv_apply] at h_nonneg
  exact h_nonneg


section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {C : Set E}

/-- At a minimizer `a` on a convex set `C`, the vector representing a within-derivative
has nonnegative inner product with every feasible displacement `u - a`. -/
lemma mirrorDescentGradientNonnegOfIsMinOn
    {F : E → ℝ} {a u grad : E} (hC : Convex ℝ C) (ha : a ∈ C) (hu : u ∈ C)
    (hmin : IsMinOn F C a)
    (hderiv : HasFDerivWithinAt F ((InnerProductSpace.toDual ℝ E) grad) C a) :
    0 ≤ inner ℝ grad (u - a) := by
  have hlocal : IsLocalMinOn F C a := hmin.isLocalMinOn
  have hsegment : segment ℝ a u ⊆ C := hC.segment_subset ha hu
  have hdir : u - a ∈ posTangentConeAt C a :=
    sub_mem_posTangentConeAt_of_segment_subset hsegment
  have hnonneg :
      0 ≤ ((InnerProductSpace.toDual ℝ E) grad) (u - a) :=
    hlocal.hasFDerivWithinAt_nonneg hderiv hdir
  simpa [InnerProductSpace.toDual_apply_apply] using hnonneg

end
