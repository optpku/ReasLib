/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Differentiation along affine segments

The pullback of a twice continuously differentiable function along a segment
is twice continuously differentiable on the unit interval. In a real
Hilbert space, its derivative at the initial endpoint pairs the gradient
with the segment direction. Its second derivative at an interior point
evaluates the bilinear Hessian twice on that direction.

For the segment from `x - v` to `x + v`, the second derivative at the
midpoint is four times the Hessian quadratic form at `x` in direction `v`.
-/

@[expose] public section

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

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

/-- At every parameter of the closed unit interval, the second within derivative of a scalar
affine pullback equals the Hessian at the image evaluated twice on the segment direction, provided
the function is twice continuously differentiable at that image. -/
lemma AffineMap.iteratedDerivWithin_two_comp_lineMap
    {f : E → ℝ} {a b : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContDiffAt ℝ 2 f (AffineMap.lineMap a b t)) :
    iteratedDerivWithin 2 (fun s : ℝ ↦ f (AffineMap.lineMap a b s)) (Set.Icc (0 : ℝ) 1) t =
      iteratedFDeriv ℝ 2 f (AffineMap.lineMap a b t) ![b - a, b - a] := by
  have hline : ContDiffAt ℝ 2 (AffineMap.lineMap a b : ℝ → E) t :=
    (AffineMap.contDiff_lineMap a b).contDiffAt
  change iteratedDerivWithin 2 (f ∘ AffineMap.lineMap a b) (Set.Icc (0 : ℝ) 1) t = _
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one (hf.comp t hline) ht,
    iteratedDeriv_vcomp_two (𝕜 := ℝ) hf hline, iteratedDerivTwoLineMap, map_zero, add_zero]
  have hvec : (fun _ : Fin 2 ↦ deriv (AffineMap.lineMap a b : ℝ → E) t) =
      ![b - a, b - a] := by
    funext i
    rw [(AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t)).deriv]
    fin_cases i <;> rfl
  rw [hvec]

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The affine trace `s ↦ x + s • (α • d)` has constant derivative `α • d`. -/
lemma AffineMap.hasDerivAt_add_smul (x d : E) (α t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • (α • d)) (α • d) t := by
  have hline : (lineMap x (x + α • d) : ℝ → E) = fun s ↦ x + s • (α • d) := by
    funext s
    rw [lineMap_apply_module', add_sub_cancel_left, add_comm]
  simpa only [hline, add_sub_cancel_left] using
    (hasDerivAt_lineMap (𝕜 := ℝ) (a := x) (b := x + α • d) (x := t))

omit [CompleteSpace E] in
/-- The affine trace along a scaled direction is twice continuously differentiable. -/
lemma AffineMap.contDiff_add_smul (x d : E) (α : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ x + t • (α • d)) := by
  have hline : (lineMap x (x + α • d) : ℝ → E) = fun t ↦ x + t • (α • d) := by
    funext t
    rw [lineMap_apply_module', add_sub_cancel_left, add_comm]
  simpa only [hline] using (contDiff_lineMap (𝕜 := ℝ) (n := 2) x (x + α • d))

omit [CompleteSpace E] in
/-- If the segment from `x` to `x + α • d` lies in `D`, the affine trace along the scaled
direction maps the closed unit interval into `D`. -/
lemma AffineMap.mapsTo_unitInterval_add_smul
    {D : Set E} (x d : E) (α : ℝ)
    (h_segment : segment ℝ x (x + α • d) ⊆ D) :
    Set.MapsTo (fun t : ℝ ↦ x + t • (α • d)) (Set.uIcc (0 : ℝ) 1) D := by
  intro t ht
  apply h_segment
  rw [segment_eq_image_lineMap]
  refine ⟨t, ?_, ?_⟩
  · simpa only [Set.uIcc_of_le zero_le_one] using ht
  · rw [lineMap_apply_module', add_sub_cancel_left, add_comm]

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
  simpa [AffineMap.lineMap_apply_module'] using!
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
    (𝕜 := ℝ) (f := f) (x := x) (y := y - x)]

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
    simpa [AffineMap.lineMap_apply_module'] using!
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
            simpa using!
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

omit [CompleteSpace E] in
/-- For a twice continuously differentiable function on a real inner product space, the second
derivative of the centered line pullback at the midpoint is four times the Hessian quadratic
form in the direction `v`. -/
lemma ContDiff.iteratedDeriv_two_comp_centered_lineMap
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (AffineMap.lineMap (x - v) (x + v) t)) (1 / 2 : ℝ) =
      4 * bilinearIteratedFDerivTwo ℝ f x v v := by
  have hmid :
      (1 / 2 : ℝ) ∈ Set.uIoo (0 : ℝ) 1 := by
    simpa [Set.uIoo_of_lt zero_lt_one] using
      (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
  have hsegment :
      segment ℝ (x - v) (x + v) ⊆ (Set.univ : Set E) := by
    intro z hz
    simp
  have hdir : (x + v) - (x - v) = (2 : ℝ) • v := by
    calc
      (x + v) - (x - v) = v + v := by abel_nf
      _ = (2 : ℝ) • v := by simp [two_smul]
  have hmidpoint : AffineMap.lineMap (x - v) (x + v) (1 / 2 : ℝ) = x := by
    rw [AffineMap.lineMap_apply_module', hdir]
    calc
      (1 / 2 : ℝ) • ((2 : ℝ) • v) + (x - v) = v + (x - v) := by simp
      _ = x := by abel_nf
  -- Isolate the only affine normalization needed for the centered pullback.
  calc
    iteratedDeriv 2 (fun t : ℝ ↦ f (AffineMap.lineMap (x - v) (x + v) t)) (1 / 2 : ℝ)
        =
          bilinearIteratedFDerivTwo ℝ f
            (AffineMap.lineMap (x - v) (x + v) (1 / 2 : ℝ))
            ((x + v) - (x - v)) ((x + v) - (x - v)) := by
              simpa using
                segmentPullbackIteratedDerivTwo (U := Set.univ) (f := f)
                  (x := x - v) (y := x + v) isOpen_univ hf.contDiffOn hsegment hmid
    _ = bilinearIteratedFDerivTwo ℝ f x ((2 : ℝ) • v) ((2 : ℝ) • v) := by
          rw [hmidpoint, hdir]
    _ = 4 * bilinearIteratedFDerivTwo ℝ f x v v := by
          calc
            bilinearIteratedFDerivTwo ℝ f x ((2 : ℝ) • v) ((2 : ℝ) • v)
                = (2 : ℝ) * ((2 : ℝ) * bilinearIteratedFDerivTwo ℝ f x v v) := by
                    simp
            _ = 4 * bilinearIteratedFDerivTwo ℝ f x v v := by
                    ring

/-- For a twice continuously differentiable function on real Euclidean space, the second derivative
of the centered line pullback at the midpoint is four times the Hessian quadratic form. -/
lemma midpointPullbackSecondDeriv_eq_fourHessianQuadratic
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : ContDiff ℝ 2 f) (x v : (EuclideanSpace ℝ (Fin n))) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (AffineMap.lineMap (x - v) (x + v) t)) (1 / 2 : ℝ) =
      4 * bilinearIteratedFDerivTwo ℝ f x v v := by
  exact hf.iteratedDeriv_two_comp_centered_lineMap x v

/-- Differentiating a real-valued function along the affine segment from `y` to `x` at zero yields the gradient pairing with direction `x - y`. -/
lemma lineMapDerivAtZero_eq_innerGradient
    (ω : E → ℝ) {x y : E} (hy_diff : DifferentiableAt ℝ ω y) :
    HasDerivAt (fun t : ℝ ↦ ω (AffineMap.lineMap y x t))
      (inner ℝ (∇ ω y) (x - y)) 0 := by
  -- Differentiate the segment pullback by the chain rule at the left endpoint `t = 0`.
  have hbase : HasFDerivAt ω (fderiv ℝ ω y) ((AffineMap.lineMap y x) (0 : ℝ)) := by
    simpa using hy_diff.hasFDerivAt
  have hline : HasDerivAt (AffineMap.lineMap y x) (x - y) (0 : ℝ) :=
    AffineMap.hasDerivAt_lineMap (a := y) (b := x) (x := (0 : ℝ))
  have hderiv : HasDerivAt (fun t : ℝ ↦ ω (AffineMap.lineMap y x t))
      (fderiv ℝ ω y (x - y)) 0 := by
    convert! HasFDerivAt.comp_hasDerivAt (0 : ℝ) hbase hline using 1 <;> simp
  -- Rewrite the Fréchet derivative value through the gradient pairing.
  simpa [inner_gradient_left (f := ω) (x := y) (y := x - y)] using hderiv
