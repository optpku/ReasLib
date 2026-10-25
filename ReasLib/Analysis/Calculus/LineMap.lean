/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Composing a twice continuously differentiable function with the affine parametrization of a
segment preserves twice continuous differentiability on the unit interval. -/
lemma segmentPullbackContDiffOn
    {U : Set E} {f : E → ℝ} {x y : E}
    (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) := by
  -- The line map stays inside the given segment, so the pullback stays in the `C²` domain.
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.uIcc (0 : ℝ) 1) U := by
    intro t ht
    apply hsegment
    rw [segment_eq_image_lineMap]
    refine ⟨t, ?_, rfl⟩
    simpa [Set.uIcc_of_lt zero_lt_one] using ht
  -- Compose the ambient `C²` function with the affine parametrization of the segment.
  refine hf.comp ?_ hmaps
  simpa [AffineMap.lineMap_apply_module'] using
    (show ContDiffOn ℝ 2 (fun t : ℝ ↦ t • (y - x) + x) (Set.uIcc (0 : ℝ) 1) from by
      fun_prop)

/-- The derivative within the unit interval at zero of an affine-segment pullback equals the
gradient paired with the segment direction. -/
lemma segmentPullbackDerivWithinZero
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    derivWithin (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) 0 =
      inner ℝ (∇ f x) (y - x) := by
  have hxU : x ∈ U := hsegment (left_mem_segment ℝ x y)
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU_open.mem_nhds hxU)
  have hdiff : DifferentiableAt ℝ f x := hfx.differentiableAt (by norm_num)
  have hu :
      UniqueDiffWithinAt ℝ (Set.uIcc (0 : ℝ) 1) 0 := by
    rw [Set.uIcc_of_lt zero_lt_one]
    exact uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt (by simp)
  have hderiv :
      HasDerivWithinAt (fun t : ℝ ↦ f (AffineMap.lineMap x y t))
        (fderiv ℝ f x (y - x)) (Set.uIcc (0 : ℝ) 1) 0 := by
    -- Apply the chain rule to the pullback `t ↦ f (lineMap x y t)` at the left endpoint.
    exact (hdiff.hasFDerivAt.comp_hasDerivWithinAt_of_eq (x := 0)
      (AffineMap.hasDerivWithinAt_lineMap
        (a := x) (b := y) (s := Set.uIcc (0 : ℝ) 1) (x := 0))
      (by simp))
  -- Convert the Fréchet derivative into the gradient pairing.
  rw [hderiv.derivWithin hu, ← inner_gradient_left
    (𝕜 := ℝ) (f := f) (x := x) (y := y - x) hdiff]

omit [CompleteSpace E] in
/-- The second iterated derivative of an affine line map vanishes. -/
lemma iteratedDerivTwoLineMap
    {x y : E} (t : ℝ) :
    iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t = 0 := by
  -- The first derivative of the affine line map is constant, so its derivative vanishes.
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hconst : deriv (AffineMap.lineMap x y : ℝ → E) = fun _ : ℝ ↦ y - x := by
    funext s
    exact (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := s)).deriv
  rw [hconst]
  exact (hasDerivAt_const t (c := y - x)).deriv

omit [CompleteSpace E] in
/-- At an interior parameter of an affine segment, the second derivative of the pullback of a
twice continuously differentiable function is its bilinear Hessian on the segment direction. -/
lemma segmentPullbackIteratedDerivTwo
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U)
    {t : ℝ} (ht : t ∈ Set.uIoo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t =
      bilinearIteratedFDerivTwo ℝ f (AffineMap.lineMap x y t) (y - x) (y - x) := by
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [Set.uIoo_of_lt zero_lt_one] using ht
  have hline_mem : AffineMap.lineMap x y t ∈ U := by
    apply hsegment
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩, rfl⟩
  have hft : ContDiffAt ℝ 2 f (AffineMap.lineMap x y t) := by
    exact hf.contDiffAt (hU_open.mem_nhds hline_mem)
  have hline : ContDiffAt ℝ 2 (AffineMap.lineMap x y : ℝ → E) t := by
    simpa [AffineMap.lineMap_apply_module'] using
      (show ContDiffAt ℝ 2 (fun s : ℝ ↦ s • (y - x) + x) t from by
        fun_prop)
  have hlineDeriv : deriv (AffineMap.lineMap x y : ℝ → E) t = y - x := by
    exact (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have hvec : (fun _ : Fin 2 ↦ deriv (AffineMap.lineMap x y : ℝ → E) t) = ![y - x, y - x] := by
    ext i
    fin_cases i <;> simp [hlineDeriv]
  -- Expand the second derivative of a composition and kill the affine second-derivative term.
  calc
    iteratedDeriv 2 (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t
        = iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y t)
            (fun _ ↦ deriv (AffineMap.lineMap x y : ℝ → E) t)
          + fderiv ℝ f (AffineMap.lineMap x y t)
              (iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t) := by
            simpa using
              (iteratedDeriv_vcomp_two (𝕜 := ℝ) (g := f)
                (f := (AffineMap.lineMap x y : ℝ → E)) (x := t) hft hline)
    _ = iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y t) ![y - x, y - x]
          + fderiv ℝ f (AffineMap.lineMap x y t)
              (iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t) := by
            rw [hvec]
    _ = iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y t) ![y - x, y - x] := by
            rw [iteratedDerivTwoLineMap]
            simp
    _ = bilinearIteratedFDerivTwo ℝ f (AffineMap.lineMap x y t) (y - x) (y - x) := by
            rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv
              (𝕜 := ℝ) (f := f) (e := AffineMap.lineMap x y t)
              (e₁ := y - x) (e₂ := y - x)]
