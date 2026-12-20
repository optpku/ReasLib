/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Hessian.Operator
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Convex
import ReasLib.Analysis.Calculus.IteratedDeriv
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convexity from the second Fréchet derivative

On an open convex set, convexity of a twice continuously differentiable
function is equivalent to nonnegativity of its second Fréchet derivative
on repeated directions. Positivity on nonzero directions gives strict
convexity. The corresponding gradient tests give monotonicity and strict
monotonicity. In a nontrivial finite-dimensional real inner-product space,
positive definiteness at a point persists on a small ball and yields strict
convexity there.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Sections 1.3 and 1.4.
-/

public section

open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {f : E → ℝ}

/-- A twice continuously differentiable real-valued function on an open convex set is convex
if and only if its second Fréchet derivative has nonnegative diagonal in every direction at
each point of the set. -/
theorem convexOn_iff_iteratedFDeriv_nonneg
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S) :
    ConvexOn ℝ S f ↔
      ∀ x ∈ S, ∀ u : E, 0 ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  rw [convexOn_iff_bilinearIteratedFDerivWithinTwo_isPosSemidef hS_open hS_convex hC2]
  have hdiag (x : E) (hx : x ∈ S) (u : E) :
      bilinearIteratedFDerivWithinTwo ℝ f S x u u = iteratedFDeriv ℝ 2 f x ![u, u] := by
    rw [bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv f
          (show UniqueDiffOn ℝ S from hS_open.uniqueDiffOn) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hS_open.uniqueDiffOn
        (hC2.contDiffAt (hS_open.mem_nhds hx)) hx]
  constructor
  · intro h x hx u
    rw [← hdiag x hx u]
    exact LinearMap.isNonneg_def.mp (h x hx).isNonneg u
  · intro h x hx
    refine LinearMap.isPosSemidef_def.mpr ⟨?_, LinearMap.isNonneg_def.mpr ?_⟩
    · rw [LinearMap.isSymm_def]
      intro u v
      have hsymm := (hC2 x hx).isSymmSndFDerivWithinAt
        (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞)) hS_open.uniqueDiffOn
        (by simpa [hS_open.interior_eq] using subset_closure hx) hx
      have hswap :
          iteratedFDerivWithin ℝ 2 f S x ![u, v] =
            iteratedFDerivWithin ℝ 2 f S x ![v, u] :=
        hsymm.iteratedFDerivWithin_cons hS_open.uniqueDiffOn hx
      simpa only [RingHom.id_apply,
        bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv f
          (show UniqueDiffOn ℝ S from hS_open.uniqueDiffOn) hx] using hswap
    · intro u
      rw [hdiag x hx u]
      exact h x hx u

/-- A twice continuously differentiable real-valued function on an open convex set is
strictly convex if its second Fréchet derivative has positive diagonal in every nonzero
direction at each point of the set. -/
theorem strictConvexOn_of_iteratedFDeriv_pos
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hPos :
      ∀ x ∈ S, ∀ u : E, u ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f x) ![u, u]) :
    StrictConvexOn ℝ S f := by
  refine ⟨hS_convex, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let I : Set ℝ := Set.Icc 0 1
  let g : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  have hmem : ∀ t ∈ I, AffineMap.lineMap x y t ∈ S := by
    intro t ht
    simpa [I] using hS_convex.lineMap_mem hx hy ht
  have hgAt : ∀ t ∈ I, ContDiffAt ℝ 2 g t := by
    intro t ht
    have hfAt : ContDiffAt ℝ 2 f (AffineMap.lineMap x y t) :=
      hC2.contDiffAt (hS_open.mem_nhds (hmem t ht))
    have hlineAt : ContDiffAt ℝ 2 (AffineMap.lineMap x y : ℝ → E) t := by
      simpa using
        (AffineMap.contDiff_lineMap x y : ContDiff ℝ 2 (AffineMap.lineMap x y : ℝ → E)).contDiffAt
    change ContDiffAt ℝ 2 (f ∘ AffineMap.lineMap x y) t
    exact ContDiffAt.comp t hfAt hlineAt
  have hgCont : ContinuousOn g I := by
    intro t ht
    exact (hgAt t ht).continuousAt.continuousWithinAt
  have hgStrict : StrictConvexOn ℝ I g := by
    -- The scalar restriction is strictly convex because its second derivative is positive.
    refine strictConvexOn_of_deriv2_pos' (convex_Icc (0 : ℝ) 1) hgCont ?_
    intro t ht
    rw [show (deriv^[2]) g t =
        (iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y t)) ![y - x, y - x] by
          have hfAt : ContDiffAt ℝ 2 f (AffineMap.lineMap x y t) :=
            hC2.contDiffAt (hS_open.mem_nhds (hmem t ht))
          rw [AffineMap.lineMap_apply_module', add_comm] at hfAt
          have hvec : (fun _ : Fin 2 ↦ y - x) = ![y - x, y - x] := by
            funext i
            fin_cases i <;> rfl
          simpa only [g, ← iteratedDeriv_eq_iterate, AffineMap.lineMap_apply_module', add_comm, hvec] using
            ReasLib.iteratedDeriv_comp_add_smul (n := 2) (x := x) (h := y - x) (t := t) hfAt]
    exact hPos _ (hmem t ht) (y - x) (sub_ne_zero.mpr hxy.symm)
  have hstrict_seg :
      g (a • (0 : ℝ) + b • (1 : ℝ)) < a • g 0 + b • g 1 := by
    -- Evaluate strict convexity on the endpoints of the unit interval.
    exact hgStrict.2 (by simp [I]) (by simp [I]) zero_ne_one ha hb hab
  have hba : 1 - b = a := by linarith
  -- The point `a • x + b • y` is the `b`-point on the segment from `x` to `y`.
  simpa [g, I, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_module, hab, hba, smul_eq_mul, add_comm, add_left_comm, add_assoc]
    using hstrict_seg

end

namespace ReasLib

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a real-valued function that is `C²` at a point of a nontrivial finite-dimensional real
inner-product space, positivity of its Hessian in every nonzero direction persists throughout
a sufficiently small ball about that point. -/
theorem exists_ball_iteratedFDeriv_pos
    [Nontrivial E]
    (f : E → ℝ) (xStar : E) (hC2 : ContDiffAt ℝ 2 f xStar)
    (hPosDef :
      ∀ y : E, y ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f xStar) ![y, y]) :
    ∃ δ > 0, ∀ z ∈ Metric.ball xStar δ, ∀ y : E, y ≠ 0 →
      0 < (iteratedFDeriv ℝ 2 f z) ![y, y] := by
  let A0 := iteratedFDeriv ℝ 2 f xStar
  let q : E → ℝ := fun y ↦ A0 ![y, y]
  -- First control the quadratic form on the unit sphere by compactness.
  have hq_cont : Continuous q := by
    have hdiag : Continuous (fun y : E ↦ (![y, y] : Fin 2 → E)) :=
      continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id
    exact A0.coe_continuous.comp hdiag
  have hsphere_compact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  have hsphere_nonempty : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u0, hu0, hu0min⟩ :=
    hsphere_compact.exists_isMinOn hsphere_nonempty hq_cont.continuousOn
  have hu0_norm : ‖u0‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu0
  have hu0_ne : u0 ≠ 0 := by
    intro hu0_zero
    simp [hu0_zero] at hu0_norm
  let m : ℝ := q u0
  have hm_pos : 0 < m := hPosDef u0 hu0_ne
  have hm_lower : ∀ u ∈ Metric.sphere (0 : E) 1, m ≤ q u := by
    intro u hu
    exact hu0min hu
  -- Then continuity of the Hessian in operator norm lets us transfer this positivity nearby.
  have hm_half_pos : 0 < m / 2 := half_pos hm_pos
  have hcontA : ContinuousAt (iteratedFDeriv ℝ 2 f) xStar :=
    hC2.continuousAt_iteratedFDeriv (k := 2) (by norm_num)
  have hA_ball :
      (iteratedFDeriv ℝ 2 f) ⁻¹' Metric.ball A0 (m / 2) ∈ 𝓝 xStar :=
    hcontA.preimage_mem_nhds (Metric.ball_mem_nhds A0 hm_half_pos)
  rcases Metric.mem_nhds_iff.mp hA_ball with ⟨δ, hδ, hδball⟩
  refine ⟨δ, hδ, ?_⟩
  intro z hz y hy
  set u : E := ‖y‖⁻¹ • y
  have hy_norm_ne : ‖y‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr hy
  have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
    simp [u, hy_norm_ne, norm_smul]
  have hu_norm : ‖u‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu_sphere
  have hzA :
      ‖iteratedFDeriv ℝ 2 f z - A0‖ < m / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hδball hz
  have hOp :
      ‖(iteratedFDeriv ℝ 2 f z - A0) ![u, u]‖ ≤ ‖iteratedFDeriv ℝ 2 f z - A0‖ := by
    have hle := (iteratedFDeriv ℝ 2 f z - A0).le_opNorm ![u, u]
    simpa [Fin.prod_univ_two, hu_norm] using hle
  have habs :
      |(iteratedFDeriv ℝ 2 f z) ![u, u] - A0 ![u, u]| < m / 2 := by
    have hzA' :
        ‖(iteratedFDeriv ℝ 2 f z - A0) ![u, u]‖ < m / 2 :=
      lt_of_le_of_lt hOp hzA
    simpa [A0, Real.norm_eq_abs] using hzA'
  have hA0_lower : m ≤ A0 ![u, u] := hm_lower u hu_sphere
  have hunit_pos : 0 < (iteratedFDeriv ℝ 2 f z) ![u, u] := by
    have hdiff_lower :
        -(m / 2) < (iteratedFDeriv ℝ 2 f z) ![u, u] - A0 ![u, u] :=
      (abs_lt.mp habs).1
    linarith
  -- Finally rescale an arbitrary nonzero direction to the unit sphere.
  have hy_expand : y = ‖y‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hy_norm_ne, one_smul]
  have hy_eval :
      (iteratedFDeriv ℝ 2 f z) ![y, y] =
        (‖y‖ * ‖y‖) * (iteratedFDeriv ℝ 2 f z) ![u, u] := by
    have hyy : (![y, y] : Fin 2 → E) = fun _ : Fin 2 ↦ ‖y‖ • u := by
      ext i
      fin_cases i <;> exact hy_expand
    have huu : (![u, u] : Fin 2 → E) = fun _ : Fin 2 ↦ u := by
      ext i
      fin_cases i <;> rfl
    have hmap :
        (iteratedFDeriv ℝ 2 f z) ![y, y] =
          ‖y‖ ^ (2 : ℕ) * (iteratedFDeriv ℝ 2 f z) ![u, u] := by
      simpa [hyy, huu] using
        (iteratedFDeriv ℝ 2 f z).map_smul_univ (fun _ : Fin 2 ↦ ‖y‖) (fun _ ↦ u)
    simpa [pow_two] using hmap
  rw [hy_eval]
  exact mul_pos (mul_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hy)) hunit_pos

/-- A real-valued function that is `C²` at a point of a nontrivial finite-dimensional real
inner-product space and has positive definite Hessian there is strictly convex on a sufficiently
small ball about that point. -/
theorem exists_ball_strictConvexOn_of_iteratedFDeriv_pos
    [hNontrivial : Nontrivial E]
    (f : E → ℝ) (xStar : E) (hC2 : ContDiffAt ℝ 2 f xStar)
    (hPosDef :
      ∀ y : E, y ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f xStar) ![y, y]) :
    ∃ δ > 0, StrictConvexOn ℝ (Metric.ball xStar δ) f := by
  obtain ⟨u, hu, hC2u⟩ := hC2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hu
  rcases exists_ball_iteratedFDeriv_pos f xStar hC2 hPosDef with ⟨δ0, hδ0, hPos0⟩
  let δ := min r δ0
  have hδ : 0 < δ := lt_min hr hδ0
  have hball_sub_u : Metric.ball xStar δ ⊆ u := by
    exact Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hr_sub
  have hC2ball : ContDiffOn ℝ 2 f (Metric.ball xStar δ) := hC2u.mono hball_sub_u
  have hPosball :
      ∀ z ∈ Metric.ball xStar δ, ∀ y : E, y ≠ 0 →
        0 < (iteratedFDeriv ℝ 2 f z) ![y, y] := by
    intro z hz y hy
    exact hPos0 z (Metric.ball_subset_ball (min_le_right _ _) hz) y hy
  refine ⟨δ, hδ, ?_⟩
  -- Localize the smoothness and curvature hypotheses to the same open ball.
  exact _root_.strictConvexOn_of_iteratedFDeriv_pos Metric.isOpen_ball (convex_ball xStar δ) hC2ball
    hPosball

end ReasLib

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S : Set E} {f : E → ℝ}

/-- The gradient of a twice continuously differentiable real-valued function on an open convex
set is monotone if and only if its Hessian quadratic form is nonnegative in every direction at
each point of the set. -/
theorem innerMonotoneOn_gradient_iff_iteratedFDeriv_nonneg
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S) :
    InnerMonotoneOn (fun x : S ↦ gradient f x) Set.univ ↔
      ∀ x ∈ S, ∀ u : E, 0 ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  have hDiff : DifferentiableOn ℝ f S := hC2.differentiableOn two_ne_zero
  exact (convexOn_iff_innerMonotoneOn_gradient (D := S) (S := S) (f := f)
    hS_open Subset.rfl hS_convex hDiff).symm.trans
      (convexOn_iff_iteratedFDeriv_nonneg hS_open hS_convex hC2)

/-- The gradient of a twice continuously differentiable real-valued function on an open convex
set is strictly monotone if its Hessian quadratic form is positive in every nonzero direction
at each point of the set. -/
theorem innerStrictMonotoneOn_gradient_of_iteratedFDeriv_pos
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hPos : ∀ x ∈ S, ∀ u : E, u ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f x) ![u, u]) :
    InnerStrictMonotoneOn (fun x : S ↦ gradient f x) Set.univ := by
  have hDiff : DifferentiableOn ℝ f S := hC2.differentiableOn two_ne_zero
  exact (strictConvexOn_iff_innerStrictMonotoneOn_gradient (D := S) (S := S) (f := f)
    hS_open Subset.rfl hS_convex hDiff).mp
      (strictConvexOn_of_iteratedFDeriv_pos hS_open hS_convex hC2 hPos)

end
