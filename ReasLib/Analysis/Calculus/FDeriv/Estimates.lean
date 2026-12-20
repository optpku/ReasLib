/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.Compact
import ReasLib.Analysis.Calculus.Gateaux.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ReasLib.Analysis.Normed.Operator.LowerBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closed-ball remainder estimates for Fréchet derivatives -/
@[expose] public section
open Topology

/-- A Fréchet derivative is characterized by arbitrarily small relative remainder bounds
on some closed ball. The codomain and scalar field need not be real. -/
theorem hasFDerivAt_iff_forall_norm_sub_le
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E →L[𝕜] F} {x : E} :
    HasFDerivAt f f' x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : E,
      ‖x - y‖ ≤ δ → ‖f y - f x - f' (y - x)‖ ≤ ε * ‖x - y‖ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    apply Metric.nhds_basis_closedBall.mem_iff.mpr
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound y (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)

/-- If `f` is differentiable on the closed segment from `x` to `y` and its derivative
difference from the derivative at `x` is bounded by `C * ‖z - x‖ ^ β`, with `C, β ≥ 0`,
then its first-order remainder at `y` is bounded by `C * ‖y - x‖ ^ (1 + β)`.
This mean-value estimate does not assert the sharp integral constant. -/
theorem norm_firstOrderRemainder_le_of_holderDerivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ ^ β) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + β) := by
  have hbound (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ ^ β := by
    apply (h z hz).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_of_mem_segment hz) hβ) hC
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    hf hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hpow : ‖y - x‖ ^ (1 + β) = ‖y - x‖ * ‖y - x‖ ^ β := by
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hβ, Real.rpow_one]
  rw [hpow]
  calc
    _ ≤ C * ‖y - x‖ ^ β * ‖y - x‖ := hmean
    _ = _ := by ring

open scoped NNReal

/-- If `g` is differentiable at every point of `s` and its Fréchet derivative is
`L`-Lipschitz on `s`, then on any segment from `x` to `y` contained in `s`, the
first-order Taylor remainder is bounded by `(L / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitzOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (L : ℝ≥0) (s : Set E) (x y : E)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hL : LipschitzOnWith L (fderiv ℝ g) s)
    (hsegment : segment ℝ x y ⊆ s) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤
      (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  -- Subtract the fixed linear prediction from the restriction of `g` to the segment.
  let d : E := y - x
  let baseDerivative : F := fderiv ℝ g x d
  let path : ℝ → F := fun t ↦ g (AffineMap.lineMap x y t) - t • baseDerivative
  have hpathDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt path
      (fderiv ℝ g (AffineMap.lineMap x y t) d - baseDerivative) t := by
    have hlineMem : AffineMap.lineMap x y t ∈ s :=
      hsegment (lineMap_mem_segment ℝ x y ht)
    have hcomposition : HasDerivAt (g ∘ AffineMap.lineMap x y)
        (fderiv ℝ g (AffineMap.lineMap x y t) d) t := by
      simpa only [d] using
        (hg (AffineMap.lineMap x y t) hlineMem).hasFDerivAt.comp_hasDerivAt t
          AffineMap.hasDerivAt_lineMap
    have hlinear : HasDerivAt (fun u : ℝ ↦ u • baseDerivative) baseDerivative t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const baseDerivative
    have hsub := hcomposition.sub hlinear
    have hpathEq : path =ᶠ[nhds t]
        ((g ∘ AffineMap.lineMap x y) - fun u : ℝ ↦ u • baseDerivative) := by
      filter_upwards with u
      rfl
    exact hsub.congr_of_eventuallyEq hpathEq
  have hx : x ∈ s := hsegment (left_mem_segment ℝ x y)
  have hderivBound (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      ‖deriv path t‖ ≤ (L : ℝ) * (t * ‖d‖ ^ 2) := by
    have hlineMem : AffineMap.lineMap x y t ∈ s :=
      hsegment (lineMap_mem_segment ℝ x y ⟨ht.1.le, ht.2.le⟩)
    have hderivativeLip :
        ‖fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x‖ ≤
          (L : ℝ) * dist (AffineMap.lineMap x y t) x := by
      simpa only [dist_eq_norm] using
        hL.dist_le_mul (AffineMap.lineMap x y t) hlineMem x hx
    rw [(hpathDeriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    calc
      ‖fderiv ℝ g (AffineMap.lineMap x y t) d - fderiv ℝ g x d‖ ≤
          ‖fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x‖ * ‖d‖ := by
        simpa only [sub_apply] using
          (fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x).le_opNorm d
      _ ≤ ((L : ℝ) * dist (AffineMap.lineMap x y t) x) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hderivativeLip (norm_nonneg d)
      _ = (L : ℝ) * (t * ‖d‖ ^ 2) := by
        rw [dist_lineMap_left]
        simp only [Real.norm_eq_abs, abs_of_pos ht.1, dist_eq_norm, d]
        rw [norm_sub_rev]
        ring
  have hpathContinuousOn : ContinuousOn path (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hpathDeriv t ht).continuousAt.continuousWithinAt
  have hpathDifferentiableOn : DifferentiableOn ℝ path (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    exact (hpathDeriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hmajorantIntegrable : IntervalIntegrable
      (fun t : ℝ ↦ (L : ℝ) * (t * ‖d‖ ^ 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hdisplacement :
      ‖path 1 - path 0‖ ≤ ∫ t in 0..1, (L : ℝ) * (t * ‖d‖ ^ 2) := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    · exact hpathContinuousOn
    · exact hpathDifferentiableOn
    · filter_upwards with t
      exact fun ht ↦ hderivBound t ht
    · exact hmajorantIntegrable
  have hintegralId : (∫ t : ℝ in 0..1, t) = 1 / 2 := by
    have hprimitive (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have hraw := ((hasDerivAt_id t).pow 2).div_const 2
      have hderivEq : ((2 : ℝ) * t ^ (2 - 1) * 1) / 2 = t := by
        ring
      have hderiv := hraw.congr_deriv hderivEq
      have hfunctionEq : (fun u : ℝ ↦ u ^ 2 / 2) =ᶠ[nhds t]
          (fun u : ℝ ↦ (id ^ 2) u / 2) := by
        filter_upwards with u
        rfl
      exact hderiv.congr_of_eventuallyEq hfunctionEq
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hprimitive t)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at heval ⊢
  -- The endpoints recover the Taylor remainder, and the scalar majorant integrates to `L / 2`.
  calc
    ‖g y - g x - fderiv ℝ g x (y - x)‖ = ‖path 1 - path 0‖ := by
      simp only [path, baseDerivative, d, AffineMap.lineMap_apply_one,
        AffineMap.lineMap_apply_zero, one_smul, zero_smul, sub_zero]
      congr 1
      module
    _ ≤ ∫ t in 0..1, (L : ℝ) * (t * ‖d‖ ^ 2) := hdisplacement
    _ = (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        hintegralId]
      simp only [d]
      ring

/-- On an open convex set, a differentiable map with `γ`-Lipschitz Fréchet derivative
has first-order Taylor remainder bounded by `(γ / 2) * ‖d‖ ^ 2` whenever both `x` and
`x + d` lie in the set. -/
lemma norm_sub_sub_fderiv_add_le_of_lipschitzOnWith
    {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set X)
    (F : X → Y)
    (x d : X)
    (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hF : DifferentiableOn ℝ F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hxd : x + d ∈ D) :
    ‖F (x + d) - F x - fderiv ℝ F x d‖ ≤ ((γ : ℝ) / 2) * ‖d‖ ^ 2 := by
  simpa only [add_sub_cancel_left] using
    norm_sub_sub_fderiv_le_of_lipschitzOnWith F γ D x (x + d)
      (fun z hz ↦ (hF z hz).differentiableAt (hD_open.mem_nhds hz))
      hLip (hD_convex.segment_subset hx hxd)

/-- On an open convex set, a differentiable map with `γ`-Lipschitz Fréchet derivative
has forward-difference error at most `(γ / 2) * |h| * ‖v‖ ^ 2` along `v` for a nonzero
step `h` whose base point and sample lie in the set. -/
theorem norm_finiteDifference_sub_fderiv_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set X) (F : X → Y) (x v : X) (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D) (hD_convex : Convex ℝ D) (hx : x ∈ D)
    (hF : DifferentiableOn ℝ F D) (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hstep : x + h • v ∈ D) (hh : h ≠ 0) :
    ‖h⁻¹ • (F (x + h • v) - F x) - fderiv ℝ F x v‖ ≤
      ((γ : ℝ) / 2) * |h| * ‖v‖ ^ 2 := by
  let error := h⁻¹ • (F (x + h • v) - F x) - fderiv ℝ F x v
  have hfactor : h • error = F (x + h • v) - F x - fderiv ℝ F x (h • v) := by
    dsimp only [error]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hh, one_smul, map_smul]
  have hquadratic :=
    norm_sub_sub_fderiv_add_le_of_lipschitzOnWith D F x (h • v) γ
      hD_open hD_convex hx hF hLip hstep
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hh)
  calc
    |h| * ‖error‖ = ‖h • error‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ((γ : ℝ) / 2) * ‖h • v‖ ^ 2 := by
      rw [hfactor]
      exact hquadratic
    _ = |h| * (((γ : ℝ) / 2) * |h| * ‖v‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      ring

/-- Along a unit basis vector `e j`, the forward-difference error for a differentiable
map with `γ`-Lipschitz Fréchet derivative on an open convex set is at most
`(γ / 2) * |h|` for a nonzero step whose base point and sample lie in the set. -/
lemma finiteDifferenceDirectionalError_le
    {n : ℕ}
    {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (D : Set X)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (γ : NNReal)
    (j : Fin n)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hF : DifferentiableOn ℝ F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hunit : ‖e j‖ = 1)
    (hstep : x + h • e j ∈ D)
    (hh : h ≠ 0) :
    ‖h⁻¹ • (F (x + h • e j) - F x) - fderiv ℝ F x (e j)‖ ≤ ((γ : ℝ) / 2) * |h| := by
  simpa only [hunit, one_pow, mul_one] using
    norm_finiteDifference_sub_fderiv_le D F x (e j) h γ
      hD_open hD_convex hx hF hLip hstep hh

namespace LALM

/-- A Lipschitz Fréchet derivative on the segment from `x` to `y` gives a first-order
Taylor remainder bounded by half the Lipschitz constant times `‖y - x‖ ^ 2`. -/
lemma norm_sub_sub_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : E → F) (L : ℝ≥0) (s : Set E) (x y : E)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hL : LipschitzOnWith L (fderiv ℝ g) s)
    (hsegment : segment ℝ x y ⊆ s) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤
      (L : ℝ) / 2 * ‖y - x‖ ^ 2 :=
  norm_sub_sub_fderiv_le_of_lipschitzOnWith g L s x y hg hL hsegment

end LALM

section SegmentRemainder

open Set
open scoped Interval

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (D : Set E) (F : E → G) (γ : NNReal)
variable {u v x : E}

/-- On an open set `D`, the ambient Fréchet derivative of a `C¹` map
gives its Gâteaux derivative within `D`. -/
private lemma isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
    (hD_open : IsOpen D)
    (hF : ContDiffOn ℝ 1 F D)
    {y : E} (hy : y ∈ D) :
    IsGateauxDerivativeWithinAt ℝ D F y (fderiv ℝ F y) := by
  have hdiff : DifferentiableOn ℝ F D := hF.differentiableOn_one
  -- Convert the ambient Fréchet derivative into the linewise within-set owner used downstream.
  intro e
  simpa [fderivWithin_of_isOpen hD_open hy] using
    ((hdiff y hy).hasFDerivWithinAt.hasLineDerivWithinAt e)

/-- On an open convex set `D`, the first-order remainder of a `C¹` map with
derivative frozen at `x ∈ D` is bounded by the supremum of the operator-norm
derivative deviation along the segment from `v` to `u`, times `‖u - v‖`. -/
theorem norm_sub_sub_fderiv_le_sSup
    (D : Set E)
    (F : E → G)
    {u v x : E}
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hF : ContDiffOn ℝ 1 F D)
    (hu : u ∈ D)
    (hv : v ∈ D)
    (_hx : x ∈ D) :
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      sSup ((fun t : ℝ ↦ ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖) ''
        Set.Icc (0 : ℝ) 1) * ‖u - v‖ := by
  let deviations : ℝ → ℝ :=
    fun t ↦ ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖
  have hline : Continuous (fun t : ℝ ↦ v + t • (u - v)) := by
    fun_prop
  have hmaps : MapsTo (fun t : ℝ ↦ v + t • (u - v)) (Set.Icc (0 : ℝ) 1) D :=
    fun _ ht ↦ hD_convex.add_smul_sub_mem hv hu ht
  have hcont : ContinuousOn (fderiv ℝ F) D :=
    hF.continuousOn_fderiv_of_isOpen hD_open le_rfl
  have hdeviations : ContinuousOn deviations (Set.Icc (0 : ℝ) 1) :=
    ((hcont.comp hline.continuousOn hmaps).sub continuousOn_const).norm
  exact norm_image_sub_sub_le_of_segment_fderiv_deviation_bound F (fderiv ℝ F)
    (x := x) (C := sSup (deviations '' Set.Icc (0 : ℝ) 1)) hD_convex
    (fun y hy ↦ isGateauxDerivativeWithinAt_fderiv_of_contDiffOn D F hD_open hF hy)
    (fun _ ht ↦ hdeviations.le_sSup_image_Icc ht) hu hv

/-- The segment point `v + t • (u - v)`, measured from `x`,
is the affine combination `(1 - t) • (v - x) + t • (u - x)`. -/
private lemma segmentPoint_sub_eq_endpointConvexCombination
    (t : ℝ) :
    (v + t • (u - v)) - x = (1 - t) • (v - x) + t • (u - x) := by
  -- Rewrite the segment as an affine line map and then shift both endpoints by `-x`.
  calc
    (v + t • (u - v)) - x = AffineMap.lineMap v u t - x := by
      simp [AffineMap.lineMap_apply_module', add_comm]
    _ = AffineMap.lineMap (v - x) (u - x) t := by
      simp [AffineMap.lineMap_apply_module, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        smul_add, add_smul]
      abel_nf
    _ = (1 - t) • (v - x) + t • (u - x) := by
      simp [AffineMap.lineMap_apply_module]

/-- Every point on the segment from `v` to `u` has distance
from `x` bounded by the corresponding convex combination of the endpoint distances. -/
private lemma segmentPoint_norm_sub_le_endpointConvexCombination
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(v + t • (u - v)) - x‖ ≤ (1 - t) * ‖v - x‖ + t * ‖u - x‖ := by
  have ht_nonneg : 0 ≤ t := ht.1
  have h_one_sub_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  -- Normalize the segment point relative to `x`, then apply the triangle inequality.
  rw [segmentPoint_sub_eq_endpointConvexCombination t]
  calc
    ‖(1 - t) • (v - x) + t • (u - x)‖ ≤ ‖(1 - t) • (v - x)‖ + ‖t • (u - x)‖ :=
      norm_add_le _ _
    _ = (1 - t) * ‖v - x‖ + t * ‖u - x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h_one_sub_nonneg, Real.norm_of_nonneg ht_nonneg]

/-- Along the segment from `v` to `u`, the derivative
deviation from `x` is bounded by the affine endpoint-distance majorant coming from the
`γ`-Lipschitz hypothesis on `fderiv ℝ F`. -/
private lemma fderivDeviation_le_segmentEndpointConvexCombination
    (hD_convex : Convex ℝ D)
    (hu : u ∈ D) (hv : v ∈ D) (hx : x ∈ D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ ≤
      (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) := by
  have hseg_mem : v + t • (u - v) ∈ D := hD_convex.add_smul_sub_mem hv hu ht
  have hlip_bound :
      ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ ≤
        (γ : ℝ) * ‖(v + t • (u - v)) - x‖ := by
    -- Apply the ambient Lipschitz bound to the current segment point and the basepoint `x`.
    simpa [dist_eq_norm] using hLip.dist_le_mul (v + t • (u - v)) hseg_mem x hx
  -- Replace the segment distance by the affine endpoint majorant.
  exact hlip_bound.trans <|
    mul_le_mul_of_nonneg_left
      (segmentPoint_norm_sub_le_endpointConvexCombination ht)
      (NNReal.coe_nonneg γ)

/-- Applying a continuous real linear functional `g` to the first-order remainder
of a `C¹` map on an open convex set gives the real interval integral of the
scalarized derivative deviation along the segment from `v` to `u`. -/
theorem apply_sub_sub_fderiv_eq_segmentIntegral
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hF : ContDiffOn ℝ 1 F D)
    (hu : u ∈ D) (hv : v ∈ D)
    (g : G →L[ℝ] ℝ) :
    g (F u - F v - (fderiv ℝ F x) (u - v)) =
      ∫ t in 0..1, (g.comp (fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x)) (u - v) := by
  let φ : E → ℝ := fun z ↦ g (F z - (fderiv ℝ F x) z)
  let ψ : E → E →L[ℝ] ℝ := fun z ↦ g.comp (fderiv ℝ F z - fderiv ℝ F x)
  have hFderivCont : ContinuousOn (fderiv ℝ F) D :=
    hF.continuousOn_fderiv_of_isOpen hD_open le_rfl
  have hψcont : ContinuousOn ψ D := by
    -- The scalarized derivative field inherits continuity from `fderiv ℝ F`.
    exact ContinuousOn.clm_comp continuousOn_const (hFderivCont.sub continuousOn_const)
  have hψhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D ψ z := by
    intro z hz
    -- Convert ambient continuity into continuity along lines within the domain.
    exact alongLineWithinAt_of_continuousOn hz hψcont
  have hψgateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D φ z (ψ z) := by
    intro z hz
    -- First subtract the frozen linear model, then compose with the scalar functional `g`.
    exact
      isGateauxDerivativeWithinAt_comp_clm g
        (isGateauxDerivativeWithinAt_sub_clm (fderiv ℝ F x)
          (isGateauxDerivativeWithinAt_fderiv_of_contDiffOn D F hD_open hF hz))
  have hFTC :=
    segmentIntegral_eq_sub φ ψ hD_convex
      hψgateaux
      hψhemi
      hv
      hu
  have hleft : φ u - φ v = g (F u - F v - (fderiv ℝ F x) (u - v)) := by
    -- Rewrite the endpoint difference into the scalarized first-order remainder.
    change g (F u - (fderiv ℝ F x) u) - g (F v - (fderiv ℝ F x) v) =
      g (F u - F v - (fderiv ℝ F x) (u - v))
    calc
      g (F u - (fderiv ℝ F x) u) - g (F v - (fderiv ℝ F x) v) =
          (g (F u) - g ((fderiv ℝ F x) u)) - (g (F v) - g ((fderiv ℝ F x) v)) := by
            rw [map_sub, map_sub]
      _ = g (F u) - g (F v) - (g ((fderiv ℝ F x) u) - g ((fderiv ℝ F x) v)) := by
            ring
      _ = g (F u - F v) - (g ((fderiv ℝ F x) u) - g ((fderiv ℝ F x) v)) := by
            rw [← map_sub]
      _ = g (F u - F v) - g ((fderiv ℝ F x) u - (fderiv ℝ F x) v) := by
            rw [← map_sub]
      _ = g (F u - F v) - g ((fderiv ℝ F x) (u - v)) := by
            congr 2
            rw [map_sub]
      _ = g (F u - F v - (fderiv ℝ F x) (u - v)) := by
            rw [← map_sub]
  -- Apply the scalar-valued segment FTC theorem to the shifted map `φ`.
  calc
    g (F u - F v - (fderiv ℝ F x) (u - v)) = φ u - φ v := hleft.symm
    _ = ∫ t in 0..1, ψ (v + t • (u - v)) (u - v) := hFTC
    _ = ∫ t in 0..1, (g.comp (fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x)) (u - v) := by
          rfl

omit [NormedSpace ℝ E] in
/-- On `[0, 1]`, the affine combination of the endpoint
distances from `x` is bounded by their maximum. -/
private lemma segmentEndpointConvexCombination_le_maxDistance
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * ‖v - x‖ + t * ‖u - x‖ ≤ max ‖u - x‖ ‖v - x‖ := by
  have ht_nonneg : 0 ≤ t := ht.1
  have h_one_sub_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hv_le : ‖v - x‖ ≤ max ‖u - x‖ ‖v - x‖ := le_max_right _ _
  have hu_le : ‖u - x‖ ≤ max ‖u - x‖ ‖v - x‖ := le_max_left _ _
  -- Bound each weighted endpoint term by the same maximum and then collapse the convex weights.
  calc
    (1 - t) * ‖v - x‖ + t * ‖u - x‖ ≤
        (1 - t) * max ‖u - x‖ ‖v - x‖ + t * max ‖u - x‖ ‖v - x‖ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hv_le h_one_sub_nonneg)
            (mul_le_mul_of_nonneg_left hu_le ht_nonneg)
    _ = max ‖u - x‖ ‖v - x‖ := by
          ring

/-- The derivative deviation along the segment from `v` to
`u` is uniformly bounded by `γ` times the maximum endpoint distance from `x`. -/
private lemma fderivDeviation_le_segmentMaxDistance
    (hD_convex : Convex ℝ D)
    (hu : u ∈ D) (hv : v ∈ D) (hx : x ∈ D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ ≤
      (γ : ℝ) * max ‖u - x‖ ‖v - x‖ := by
  -- First use the affine endpoint-distance majorant, then dominate it by the endpoint maximum.
  refine (fderivDeviation_le_segmentEndpointConvexCombination
    (D := D) (F := F) (γ := γ) hD_convex hu hv hx hLip ht).trans ?_
  exact mul_le_mul_of_nonneg_left
    (segmentEndpointConvexCombination_le_maxDistance (u := u) (v := v) (x := x) ht)
    (NNReal.coe_nonneg γ)

/-- The affine endpoint-distance majorant integrates over
`[0, 1]` to the arithmetic mean of its endpoint values. -/
private lemma affineEndpointDistanceIntegral_eq_average
    (a b : ℝ) :
    ∫ t in 0..1, ((1 - t) * a + t * b) = (a + b) / 2 := by
  have hIntegralId :
      ∫ t in 0..1, t = (1 : ℝ) / 2 := by
    rw [integral_id]
    norm_num
  have hConstInt :
      IntervalIntegrable (fun _ : ℝ ↦ a) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hLinearInt :
      IntervalIntegrable (fun t : ℝ ↦ t * (b - a)) MeasureTheory.volume 0 1 := by
    exact (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  -- Rewrite the affine function as `a + t * (b - a)` and integrate termwise.
  calc
    ∫ t in 0..1, ((1 - t) * a + t * b) = ∫ t in 0..1, (a + t * (b - a)) := by
      congr with t
      ring
    _ = (∫ t in 0..1, a) + ∫ t in 0..1, t * (b - a) := by
      exact intervalIntegral.integral_add hConstInt hLinearInt
    _ = a + (∫ t in 0..1, t) * (b - a) := by
      simp [intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
    _ = a + ((1 : ℝ) / 2) * (b - a) := by rw [hIntegralId]
    _ = (a + b) / 2 := by ring

/-- After scalarizing by a dual functional of norm at most
`1`, the segment integrand is controlled by the affine endpoint-distance majorant. -/
private lemma scalarizedSegmentIntegrand_abs_le_endpointAverageMajorant
    (g : G →L[ℝ] ℝ)
    (hg_norm : ‖g‖ ≤ 1)
    (hD_convex : Convex ℝ D)
    (hu : u ∈ D) (hv : v ∈ D) (hx : x ∈ D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(g.comp (fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x)) (u - v)| ≤
      (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖ := by
  -- Convert the scalar quantity to a norm and then use operator-norm bounds twice.
  calc
    |(g.comp (fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x)) (u - v)| =
        ‖g ((fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x) (u - v))‖ := by
          simp [Real.norm_eq_abs]
    _ ≤ ‖g‖ * ‖(fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x) (u - v)‖ := by
          simpa using ContinuousLinearMap.le_opNorm g
            ((fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x) (u - v))
    _ ≤ ‖g‖ * (‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ * ‖u - v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ * ‖u - v‖) := by
          gcongr
    _ = ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖ * ‖u - v‖ := by ring
    _ ≤ ((γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖)) * ‖u - v‖ := by
          gcongr
          exact fderivDeviation_le_segmentEndpointConvexCombination
            (D := D) (F := F) (γ := γ) hD_convex hu hv hx hLip ht
    _ = (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖ := by
          ring

/-- For a `C¹` map on an open convex set `D` with `γ`-Lipschitz Fréchet derivative,
the first-order remainder between `u, v ∈ D` with derivative frozen at `x ∈ D`
is bounded by `γ * ((‖u - x‖ + ‖v - x‖) / 2) * ‖u - v‖`. At `v = x` this
gives the quadratic remainder bound with coefficient `γ / 2`. -/
theorem norm_sub_sub_fderiv_le_mul_average
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hF : ContDiffOn ℝ 1 F D)
    (hu : u ∈ D)
    (hv : v ∈ D)
    (hx : x ∈ D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D):
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      (γ : ℝ) * ((‖u - x‖ + ‖v - x‖) / 2) * ‖u - v‖ := by
  let r : G := F u - F v - (fderiv ℝ F x) (u - v)
  obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' (𝕜 := ℝ) r
  let ψ : E → E →L[ℝ] ℝ := fun z ↦ g.comp (fderiv ℝ F z - fderiv ℝ F x)
  have hFderivCont : ContinuousOn (fderiv ℝ F) D :=
    hF.continuousOn_fderiv_of_isOpen hD_open le_rfl
  have hψcont : ContinuousOn ψ D := by
    -- The scalarized derivative field inherits continuity from `fderiv ℝ F`.
    exact ContinuousOn.clm_comp continuousOn_const (hFderivCont.sub continuousOn_const)
  have hψhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D ψ z := by
    intro z hz
    -- Convert ambient continuity into continuity along lines within the domain.
    exact alongLineWithinAt_of_continuousOn hz hψcont
  have hsegment :
      g r = ∫ t in 0..1, ψ (v + t • (u - v)) (u - v) := by
    -- Scalarize the remainder and rewrite it as the segment integral from the imported FTC owner.
    simpa [r, ψ] using
      apply_sub_sub_fderiv_eq_segmentIntegral
        (D := D) (F := F) (u := u) (v := v) (x := x)
        hD_open hD_convex hF hu hv g
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |ψ (v + t • (u - v)) (u - v)| ≤
          (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖ := by
    intro t ht
    -- Control each scalarized integrand value by the affine endpoint-distance majorant.
    simpa [ψ] using
      scalarizedSegmentIntegrand_abs_le_endpointAverageMajorant
        (D := D) (F := F) (γ := γ) (u := u) (v := v) (x := x)
        g hg_norm hD_convex hu hv hx hLip ht
  have hsegmentCont :
      ContinuousOn
        (fun t ↦ ψ (v + t • (u - v)) (u - v))
        (Set.Icc (0 : ℝ) 1) :=
    segmentIntegrandContinuousOn_of_alongLine (F' := ψ) hD_convex hψhemi hv hu
  have habsInt :
      IntervalIntegrable
        (fun t ↦ |ψ (v + t • (u - v)) (u - v)|)
        MeasureTheory.volume
        0
        1 := by
    -- Absolute values preserve continuity of the segment integrand, hence interval integrability.
    exact hsegmentCont.abs.intervalIntegrable_of_Icc zero_le_one
  have hupperCont :
      ContinuousOn
        (fun t : ℝ ↦ (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖)
        (Set.Icc (0 : ℝ) 1) := by
    -- The affine scalar majorant is continuous on the compact interval `[0, 1]`.
    fun_prop
  have hupperInt :
      IntervalIntegrable
        (fun t : ℝ ↦ (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖)
        MeasureTheory.volume
        0
        1 := by
    exact hupperCont.intervalIntegrable_of_Icc zero_le_one
  -- Compare the scalar integral with the affine majorant and then evaluate the latter exactly.
  calc
    ‖r‖ = |∫ t in 0..1, ψ (v + t • (u - v)) (u - v)| := by
      have hgr_nonneg : 0 ≤ g r := by
        rw [hg_eval]
        exact norm_nonneg r
      calc
        ‖r‖ = g r := by simpa [r] using hg_eval.symm
        _ = |g r| := by symm; exact abs_of_nonneg hgr_nonneg
        _ = |∫ t in 0..1, ψ (v + t • (u - v)) (u - v)| := by rw [hsegment]
    _ ≤ ∫ t in 0..1, |ψ (v + t • (u - v)) (u - v)| := by
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in 0..1, (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖ := by
      exact intervalIntegral.integral_mono_on zero_le_one habsInt hupperInt hpointwise
    _ = (γ : ℝ) * ((‖v - x‖ + ‖u - x‖) / 2) * ‖u - v‖ := by
      calc
        ∫ t in 0..1, (γ : ℝ) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖) * ‖u - v‖ =
            ∫ t in 0..1,
              (((γ : ℝ) * ‖u - v‖) * ((1 - t) * ‖v - x‖ + t * ‖u - x‖)) := by
                congr with t
                ring
        _ = ((γ : ℝ) * ‖u - v‖) *
              ∫ t in 0..1, ((1 - t) * ‖v - x‖ + t * ‖u - x‖) := by
                rw [intervalIntegral.integral_const_mul]
        _ = ((γ : ℝ) * ‖u - v‖) * ((‖v - x‖ + ‖u - x‖) / 2) := by
                rw [affineEndpointDistanceIntegral_eq_average]
        _ = (γ : ℝ) * ((‖v - x‖ + ‖u - x‖) / 2) * ‖u - v‖ := by
                ring
    _ = (γ : ℝ) * ((‖u - x‖ + ‖v - x‖) / 2) * ‖u - v‖ := by
      ring_nf

end SegmentRemainder

section LocalBiLipschitz

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local bi-Lipschitz bounds near `x` on `D` with radius `ε` and slopes
`0 < α < β`. Both norm estimates hold on the relative closed ball. -/
structure LocalBiLipschitzBounds
    (D : Set E)
    (F : E → E)
    (x : E)
    (ε α β : ℝ) : Prop where
  eps_pos : 0 < ε
  alpha_pos : 0 < α
  alpha_lt_beta : α < β
  lower :
    ∀ ⦃u v : E⦄,
      u ∈ D →
      v ∈ D →
      max ‖u - x‖ ‖v - x‖ ≤ ε →
      α * ‖u - v‖ ≤ ‖F u - F v‖
  upper :
    ∀ ⦃u v : E⦄,
      u ∈ D →
      v ∈ D →
      max ‖u - x‖ ‖v - x‖ ≤ ε →
      ‖F u - F v‖ ≤ β * ‖u - v‖

/-- On a subsingleton space, every positive radius and every pair of slopes
`0 < α < β` give local bi-Lipschitz bounds because both norm differences vanish. -/
def LocalBiLipschitzBounds.ofSubsingleton
    {D : Set E} {F : E → E} {x : E} {ε α β : ℝ}
    (hsub : Subsingleton E) (hε : 0 < ε) (hα : 0 < α) (hαβ : α < β) :
    LocalBiLipschitzBounds D F x ε α β := by
  refine ⟨hε, hα, hαβ, ?_, ?_⟩
  · intro u v hu hv huv
    have huv' : u = v := hsub.elim u v
    subst huv'
    simp
  · intro u v hu hv huv
    have huv' : u = v := hsub.elim u v
    subst huv'
    simp

/-- On a subsingleton space every pair of points coincides, so radius `1` and slopes
`1` and `2` give local bi-Lipschitz bounds on any set. -/
lemma LocalBiLipschitzBounds.exists_of_subsingleton
    (D : Set E)
    (F : E → E)
    (x : E)
    (hsub : Subsingleton E) :
    ∃ ε α β : ℝ, LocalBiLipschitzBounds D F x ε α β :=
  ⟨1, 1, 2, LocalBiLipschitzBounds.ofSubsingleton hsub zero_lt_one zero_lt_one (by norm_num)⟩

/-- For a continuously differentiable map on an open convex set with
Lipschitz Fréchet derivative, the linearization remainder for two points is bounded by
the derivative Lipschitz constant times the greater endpoint distance from the base
point times the distance between the endpoints. -/
lemma norm_sub_sub_fderiv_le_mul_max
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : Set E)
    (F : E → G)
    (x : E)
    (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hcont : ContDiffOn ℝ 1 F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    {u v : E}
    (hu : u ∈ D)
    (hv : v ∈ D)
    (hx : x ∈ D) :
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      (γ : ℝ) * max ‖u - x‖ ‖v - x‖ * ‖u - v‖ := by
  -- Continuous differentiability on the open domain gives differentiability along the segment.
  have hDiff :
      ∀ z ∈ segment ℝ v u, DifferentiableAt ℝ F z := by
    intro z hz
    have hzD : z ∈ D := hD_convex.segment_subset hv hu hz
    exact (hcont.differentiableOn_one z hzD).differentiableAt (hD_open.mem_nhds hzD)
  have hbound :
      ∀ z ∈ segment ℝ v u,
        ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤
          (γ : ℝ) * max ‖u - x‖ ‖v - x‖ := by
    intro z hz
    have hzD : z ∈ D := hD_convex.segment_subset hv hu hz
    -- Convexity of the closed ball bounds the distance to the base point along the segment.
    have huBall : u ∈ Metric.closedBall x (max ‖u - x‖ ‖v - x‖) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using le_max_left ‖u - x‖ ‖v - x‖
    have hvBall : v ∈ Metric.closedBall x (max ‖u - x‖ ‖v - x‖) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using le_max_right ‖u - x‖ ‖v - x‖
    have hzBall : z ∈ Metric.closedBall x (max ‖u - x‖ ‖v - x‖) := by
      exact (convex_closedBall x (max ‖u - x‖ ‖v - x‖)).segment_subset hvBall huBall hz
    have hz_norm : ‖z - x‖ ≤ max ‖u - x‖ ‖v - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzBall
    have hderiv :
        ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ (γ : ℝ) * ‖z - x‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul z hzD x hx
    exact hderiv.trans (mul_le_mul_of_nonneg_left hz_norm (NNReal.coe_nonneg γ))
  have hvSeg : v ∈ segment ℝ v u := by
    simpa using left_mem_segment ℝ v u
  have huSeg : u ∈ segment ℝ v u := by
    simpa using right_mem_segment ℝ v u
  exact Convex.norm_image_sub_le_of_norm_fderiv_le'
    hDiff hbound (convex_segment (𝕜 := ℝ) v u) hvSeg huSeg

/-- For positive `μ` and nonnegative `c`, the displayed radius and slopes
`ε`, `α`, and `β` satisfy `0 < ε`, `0 < α < β`, and `γ * ε ≤ α`. -/
lemma localBiLipschitz_constants_spec
    (γ : NNReal)
    {μ c : ℝ}
    (hμ_pos : 0 < μ)
    (hc_nonneg : 0 ≤ c) :
    let ε : ℝ := 1 / (2 * μ * ((γ : ℝ) + 1))
    let α : ℝ := 1 / (2 * μ)
    let β : ℝ := α + c + (γ : ℝ) * ε + 1
    0 < ε ∧ 0 < α ∧ α < β ∧ (γ : ℝ) * ε ≤ α := by
  -- The chosen radius makes the remainder coefficient at most `α`, and `β` has extra slack by
  -- construction.
  dsimp
  have hγ_nonneg : 0 ≤ (γ : ℝ) := NNReal.coe_nonneg γ
  have hγ_add_one_pos : 0 < (γ : ℝ) + 1 := by linarith
  have htwo_mul_pos : 0 < 2 * μ := by nlinarith
  have hdenom_pos : 0 < 2 * μ * ((γ : ℝ) + 1) := by nlinarith
  have hε_pos : 0 < 1 / (2 * μ * ((γ : ℝ) + 1)) := one_div_pos.mpr hdenom_pos
  have hα_pos : 0 < 1 / (2 * μ) := one_div_pos.mpr htwo_mul_pos
  have hγ_eps_le :
      (γ : ℝ) * (1 / (2 * μ * ((γ : ℝ) + 1))) ≤ 1 / (2 * μ) := by
    have hgamma_le : (γ : ℝ) ≤ (γ : ℝ) + 1 := by linarith
    have hscale_nonneg : 0 ≤ 1 / (2 * μ) := le_of_lt hα_pos
    calc
      (γ : ℝ) * (1 / (2 * μ * ((γ : ℝ) + 1)))
          = (1 / (2 * μ)) * ((γ : ℝ) / ((γ : ℝ) + 1)) := by
              field_simp [hμ_pos.ne', hγ_add_one_pos.ne']
      _ ≤ (1 / (2 * μ)) * 1 := by
            have hdiv_le_one : (γ : ℝ) / ((γ : ℝ) + 1) ≤ 1 := by
              apply (div_le_iff₀ hγ_add_one_pos).2
              nlinarith
            gcongr
      _ = 1 / (2 * μ) := by ring
  have hβ_gap_pos :
      0 < c + (γ : ℝ) * (1 / (2 * μ * ((γ : ℝ) + 1))) + 1 := by
    nlinarith
  constructor
  · exact hε_pos
  constructor
  · exact hα_pos
  constructor
  · nlinarith
  · exact hγ_eps_le

/-- A continuously differentiable self-map with Lipschitz Fréchet derivative
on an open convex set admits local bi-Lipschitz bounds relative to that set near any
point where the derivative is invertible. -/
theorem exists_localBiLipschitzBounds_of_fderiv_isInvertible
    (D : Set E)
    (F : E → E)
    (x : E)
    (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hcont : ContDiffOn ℝ 1 F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hInv : (fderiv ℝ F x).IsInvertible) :
    ∃ ε α β : ℝ, LocalBiLipschitzBounds D F x ε α β := by
  by_cases hsub : Subsingleton E
  · -- On a subsingleton space, the conclusion is immediate because every pair `u, v` is equal.
    exact LocalBiLipschitzBounds.exists_of_subsingleton D F x hsub
  · -- Combine the linearization remainder with the inverse-operator lower bound at `x`.
    rcases hInv with ⟨A, hA⟩
    let μ : ℝ := ‖(A.symm : E →L[ℝ] E)‖
    let ε : ℝ := 1 / (2 * μ * ((γ : ℝ) + 1))
    let α : ℝ := 1 / (2 * μ)
    let β : ℝ := α + ‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ε + 1
    have hA' : fderiv ℝ F x = (A : E →L[ℝ] E) := hA.symm
    have hμ_pos : 0 < μ := by
      -- The derivative equivalence has nonzero inverse norm in the nontrivial branch.
      dsimp [μ]
      rcases A.subsingleton_or_norm_symm_pos with hsub' | hμ_pos
      · exact False.elim (hsub hsub')
      · exact hμ_pos
    have hconstants :
        0 < ε ∧ 0 < α ∧ α < β ∧ (γ : ℝ) * ε ≤ α := by
      -- Package the scalar inequalities once so the main estimate only handles norms.
      simpa [μ, ε, α, β] using
        localBiLipschitz_constants_spec (γ := γ) (μ := μ) (c := ‖(A : E →L[ℝ] E)‖)
          hμ_pos (norm_nonneg _)
    rcases hconstants with ⟨hε_pos, hα_pos, hα_lt_beta, hγε_le_α⟩
    refine ⟨ε, α, β, ?_⟩
    refine ⟨hε_pos, hα_pos, hα_lt_beta, ?_, ?_⟩
    · intro u v hu hv huv
      -- First bound the Taylor remainder at `x`, then absorb it into the inverse-derivative
      -- lower estimate.
      have herr :
          ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ ≤
            (γ : ℝ) * max ‖u - x‖ ‖v - x‖ * ‖u - v‖ := by
        simpa [hA'] using
          norm_sub_sub_fderiv_le_mul_max D F x γ hD_open hD_convex hcont hLip hu hv hx
      have hγε :
          (γ : ℝ) * max ‖u - x‖ ‖v - x‖ ≤ (γ : ℝ) * ε := by
        exact mul_le_mul_of_nonneg_left huv (NNReal.coe_nonneg γ)
      have herr' :
          ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ ≤
            ((γ : ℝ) * ε) * ‖u - v‖ := by
        exact herr.trans (mul_le_mul_of_nonneg_right hγε (norm_nonneg (u - v)))
      have hlinear_le :
          ‖(A : E →L[ℝ] E) (u - v)‖ ≤ ‖F u - F v‖ + ((γ : ℝ) * ε) * ‖u - v‖ := by
        -- Rewrite the linear part as the image difference minus the remainder, then use the
        -- triangle inequality.
        calc
          ‖(A : E →L[ℝ] E) (u - v)‖ =
              ‖F u - F v - (F u - F v - (A : E →L[ℝ] E) (u - v))‖ := by
                simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          _ ≤ ‖F u - F v‖ + ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ := norm_sub_le _ _
          _ ≤ ‖F u - F v‖ + ((γ : ℝ) * ε) * ‖u - v‖ := by
            gcongr
      have hmain :
          (1 / μ) * ‖u - v‖ ≤ ‖F u - F v‖ + α * ‖u - v‖ := by
        calc
          (1 / μ) * ‖u - v‖ ≤ ‖(A : E →L[ℝ] E) (u - v)‖ := by
            simpa [μ] using ContinuousLinearEquiv.inv_norm_symm_mul_norm_le A (u - v)
          _ ≤ ‖F u - F v‖ + ((γ : ℝ) * ε) * ‖u - v‖ := hlinear_le
          _ ≤ ‖F u - F v‖ + α * ‖u - v‖ := by
            gcongr
      -- The special choice `α = 1 / (2 * μ)` leaves exactly half of the inverse bound on the
      -- right-hand side.
      have hhalf :
          α * ‖u - v‖ = ((1 / μ) * ‖u - v‖) / 2 := by
        dsimp [α]
        field_simp [hμ_pos.ne']
      rw [hhalf] at hmain
      nlinarith [hmain, norm_nonneg (F u - F v)]
    · intro u v hu hv huv
      -- The same remainder estimate plus the operator norm bound gives the upper Lipschitz
      -- constant.
      have herr :
          ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ ≤
            (γ : ℝ) * max ‖u - x‖ ‖v - x‖ * ‖u - v‖ := by
        simpa [hA'] using
          norm_sub_sub_fderiv_le_mul_max D F x γ hD_open hD_convex hcont hLip hu hv hx
      have hγε :
          (γ : ℝ) * max ‖u - x‖ ‖v - x‖ ≤ (γ : ℝ) * ε := by
        exact mul_le_mul_of_nonneg_left huv (NNReal.coe_nonneg γ)
      have herr' :
          ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ ≤
            ((γ : ℝ) * ε) * ‖u - v‖ := by
        exact herr.trans (mul_le_mul_of_nonneg_right hγε (norm_nonneg (u - v)))
      have hupper_core :
          ‖F u - F v‖ ≤ ‖(A : E →L[ℝ] E) (u - v)‖ + ((γ : ℝ) * ε) * ‖u - v‖ := by
        -- Split the image difference into its linearized part and the first-order remainder.
        calc
          ‖F u - F v‖ =
              ‖(F u - F v - (A : E →L[ℝ] E) (u - v)) + (A : E →L[ℝ] E) (u - v)‖ := by
                simp [sub_eq_add_neg, add_assoc, add_left_comm]
          _ ≤ ‖F u - F v - (A : E →L[ℝ] E) (u - v)‖ + ‖(A : E →L[ℝ] E) (u - v)‖ :=
                norm_add_le _ _
          _ ≤ ((γ : ℝ) * ε) * ‖u - v‖ + ‖(A : E →L[ℝ] E) (u - v)‖ := by
            gcongr
          _ = ‖(A : E →L[ℝ] E) (u - v)‖ + ((γ : ℝ) * ε) * ‖u - v‖ := by ring
      calc
        ‖F u - F v‖ ≤ ‖(A : E →L[ℝ] E) (u - v)‖ + ((γ : ℝ) * ε) * ‖u - v‖ := hupper_core
        _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖u - v‖ + ((γ : ℝ) * ε) * ‖u - v‖ := by
          gcongr
          exact (A : E →L[ℝ] E).le_opNorm (u - v)
        _ = (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ε) * ‖u - v‖ := by ring
        _ ≤ β * ‖u - v‖ := by
          apply mul_le_mul_of_nonneg_right
          · dsimp [β]
            nlinarith [hα_pos]
          · exact norm_nonneg (u - v)

end LocalBiLipschitz

section

open Filter

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `F` be a continuously differentiable self-map on an open convex set `D`, with
Lipschitz Fréchet derivative and derivative `A` a continuous linear equivalence at `x ∈ D`.
If the maximum of the distances of `u` and `v` from `x` tends to zero along `l`, and both
the input and image errors of `v` are eventually nonzero, the limsup of the ratio of
input errors is at most `‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖` times the limsup
of the ratio of image errors. Both real ratios are viewed in `ENNReal` via `ENNReal.ofReal`. -/
theorem limsup_norm_div_norm_le_of_fderiv_equiv
    {α : Type u}
    (D : Set E)
    (F : E → E)
    (x : E)
    (γ : NNReal)
    (A : E ≃L[ℝ] E)
    (u v : α → E)
    (l : Filter α)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hcont : ContDiffOn ℝ 1 F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hA : fderiv ℝ F x = (A : E →L[ℝ] E))
    (hω : Tendsto (fun t ↦ max ‖u t - x‖ ‖v t - x‖) l (nhds 0))
    (hv_ne : ∀ᶠ t in l, v t ≠ x)
    (hFv_ne : ∀ᶠ t in l, F (v t) ≠ F x) :
    l.limsup (fun t ↦ ENNReal.ofReal (‖u t - x‖ / ‖v t - x‖)) ≤
      ENNReal.ofReal (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        l.limsup (fun t ↦ ENNReal.ofReal (‖F (u t) - F x‖ / ‖F (v t) - F x‖)) := by
  rcases l.eq_or_neBot with rfl | hl
  · -- The bottom-filter branch collapses both limsups to `0`.
    simp
  rcases subsingleton_or_nontrivial E with hsub | hE
  · obtain ⟨t, ht⟩ := hv_ne.exists
    exact (ht (hsub.elim (v t) x)).elim
  let ω : α → ℝ := fun t ↦ max ‖u t - x‖ ‖v t - x‖
  let κ : α → ℝ := fun t ↦
    (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) /
      ((1 / ‖(A.symm : E →L[ℝ] E)‖) - (γ : ℝ) * ω t)
  let factor : α → ENNReal := fun t ↦ ENNReal.ofReal (κ t)
  let lhs : α → ENNReal := fun t ↦ ENNReal.ofReal (‖u t - x‖ / ‖v t - x‖)
  let rhs : α → ENNReal := fun t ↦ ENNReal.ofReal (‖F (u t) - F x‖ / ‖F (v t) - F x‖)
  let μ : ℝ := ‖(A.symm : E →L[ℝ] E)‖
  let ε : ℝ := 1 / (2 * μ * ((γ : ℝ) + 1))
  let α₀ : ℝ := 1 / (2 * μ)
  let K : ℝ := ‖(A : E →L[ℝ] E)‖ * μ
  have hμ_pos : 0 < μ := by
    simpa [μ] using A.norm_symm_pos
  have hA_pos : 0 < ‖(A : E →L[ℝ] E)‖ := by
    simpa using A.norm_pos
  have hK_pos : 0 < K := by
    exact mul_pos hA_pos hμ_pos
  have hconstants :
      0 < ε ∧ 0 < α₀ ∧ α₀ < α₀ + ‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ε + 1 ∧
        (γ : ℝ) * ε ≤ α₀ := by
    simpa [μ, ε, α₀] using
      localBiLipschitz_constants_spec (γ := γ) (μ := μ) (c := ‖(A : E →L[ℝ] E)‖)
        hμ_pos (norm_nonneg _)
  rcases hconstants with ⟨hε_pos, hα₀_pos, -, hγε_le_α₀⟩
  have htwoα₀ : (2 : ℝ) * α₀ = 1 / μ := by
    dsimp [α₀]
    field_simp [hμ_pos.ne']
  have hω_small : ∀ᶠ t in l, ω t < ε := by
    have hω' : Tendsto ω l (nhds 0) := by simpa [ω] using hω
    exact (tendsto_order.1 hω').2 _ hε_pos
  -- First squeeze the common radius `ω t` to `0`, then deduce `u t → x` and `v t → x`.
  have hu_tendsto : Tendsto u l (nhds x) := by
    refine Metric.tendsto_nhds.2 ?_
    intro δ hδ
    have hω' : Tendsto ω l (nhds 0) := by simpa [ω] using hω
    have hsmall : ∀ᶠ t in l, ω t < δ := (tendsto_order.1 hω').2 _ hδ
    filter_upwards [hsmall] with t ht
    simpa [ω, dist_eq_norm] using
      (lt_of_le_of_lt (le_max_left ‖u t - x‖ ‖v t - x‖) ht)
  have hv_tendsto : Tendsto v l (nhds x) := by
    refine Metric.tendsto_nhds.2 ?_
    intro δ hδ
    have hω' : Tendsto ω l (nhds 0) := by simpa [ω] using hω
    have hsmall : ∀ᶠ t in l, ω t < δ := (tendsto_order.1 hω').2 _ hδ
    filter_upwards [hsmall] with t ht
    simpa [ω, dist_eq_norm] using
      (lt_of_le_of_lt (le_max_right ‖u t - x‖ ‖v t - x‖) ht)
  have hu_memD : ∀ᶠ t in l, u t ∈ D := hu_tendsto (hD_open.mem_nhds hx)
  have hv_memD : ∀ᶠ t in l, v t ∈ D := hv_tendsto (hD_open.mem_nhds hx)
  -- At each large `t`, combine the base-point Taylor remainder with the operator bounds.
  have hpointwise :
      ∀ᶠ t in l, lhs t ≤ factor t * rhs t := by
    filter_upwards [hu_memD, hv_memD, hv_ne, hFv_ne, hω_small] with t huD hvD hvx_ne hFv hxω
    have hω_le_ε : ω t ≤ ε := le_of_lt hxω
    have hγω_le_α₀ : (γ : ℝ) * ω t ≤ α₀ := by
      calc
        (γ : ℝ) * ω t ≤ (γ : ℝ) * ε := by
          gcongr
        _ ≤ α₀ := hγε_le_α₀
    have hlower_pos : 0 < (1 / μ) - (γ : ℝ) * ω t := by
      have hα₀_le : α₀ ≤ (1 / μ) - (γ : ℝ) * ω t := by
        nlinarith [htwoα₀, hγω_le_α₀]
      exact lt_of_lt_of_le hα₀_pos hα₀_le
    have hupper_nonneg : 0 ≤ ‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t := by
      positivity
    have hv_norm_pos : 0 < ‖v t - x‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hvx_ne)
    have hFv_norm_pos : 0 < ‖F (v t) - F x‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hFv)
    have herr_u0 :
        ‖F (u t) - F x - (A : E →L[ℝ] E) (u t - x)‖ ≤
          (γ : ℝ) * max ‖u t - x‖ ‖x - x‖ * ‖u t - x‖ := by
      simpa [hA] using
        norm_sub_sub_fderiv_le_mul_max D F x γ hD_open hD_convex hcont hLip huD hx hx
    have herr_u :
        ‖F (u t) - F x - (A : E →L[ℝ] E) (u t - x)‖ ≤
          (γ : ℝ) * ω t * ‖u t - x‖ := by
      refine herr_u0.trans ?_
      have hmax_le : max ‖u t - x‖ ‖x - x‖ ≤ ω t := by
        dsimp [ω]
        simpa using le_max_left ‖u t - x‖ ‖v t - x‖
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax_le (NNReal.coe_nonneg γ))
        (norm_nonneg _)
    have herr_v0 :
        ‖F (v t) - F x - (A : E →L[ℝ] E) (v t - x)‖ ≤
          (γ : ℝ) * max ‖v t - x‖ ‖x - x‖ * ‖v t - x‖ := by
      simpa [hA] using
        norm_sub_sub_fderiv_le_mul_max D F x γ hD_open hD_convex hcont hLip hvD hx hx
    have herr_v :
        ‖F (v t) - F x - (A : E →L[ℝ] E) (v t - x)‖ ≤
          (γ : ℝ) * ω t * ‖v t - x‖ := by
      refine herr_v0.trans ?_
      have hmax_le : max ‖v t - x‖ ‖x - x‖ ≤ ω t := by
        dsimp [ω]
        simpa using le_max_right ‖u t - x‖ ‖v t - x‖
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax_le (NNReal.coe_nonneg γ))
        (norm_nonneg _)
    have hlinear_u :
        ‖(A : E →L[ℝ] E) (u t - x)‖ ≤
          ‖F (u t) - F x‖ + (γ : ℝ) * ω t * ‖u t - x‖ := by
      have hdecomp :
          (A : E →L[ℝ] E) (u t - x) =
            F (u t) - F x - (F (u t) - F x - (A : E →L[ℝ] E) (u t - x)) := by
        abel_nf
      calc
        ‖(A : E →L[ℝ] E) (u t - x)‖ =
            ‖F (u t) - F x - (F (u t) - F x - (A : E →L[ℝ] E) (u t - x))‖ := by
              simpa using congrArg norm hdecomp
        _ ≤ ‖F (u t) - F x‖ + ‖F (u t) - F x - (A : E →L[ℝ] E) (u t - x)‖ :=
              norm_sub_le _ _
        _ ≤ ‖F (u t) - F x‖ + (γ : ℝ) * ω t * ‖u t - x‖ := by
          gcongr
    have hlower :
        ((1 / μ) - (γ : ℝ) * ω t) * ‖u t - x‖ ≤ ‖F (u t) - F x‖ := by
      have hmain :
          (1 / μ) * ‖u t - x‖ ≤
            ‖F (u t) - F x‖ + (γ : ℝ) * ω t * ‖u t - x‖ := by
        calc
          (1 / μ) * ‖u t - x‖ ≤ ‖(A : E →L[ℝ] E) (u t - x)‖ := by
            simpa [μ] using ContinuousLinearEquiv.inv_norm_symm_mul_norm_le A (u t - x)
          _ ≤ ‖F (u t) - F x‖ + (γ : ℝ) * ω t * ‖u t - x‖ := hlinear_u
      nlinarith [hmain]
    have hupper :
        ‖F (v t) - F x‖ ≤
          (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) * ‖v t - x‖ := by
      have hupper_core :
          ‖F (v t) - F x‖ ≤
            ‖(A : E →L[ℝ] E) (v t - x)‖ + (γ : ℝ) * ω t * ‖v t - x‖ := by
        calc
          ‖F (v t) - F x‖ =
              ‖(F (v t) - F x - (A : E →L[ℝ] E) (v t - x)) +
                  (A : E →L[ℝ] E) (v t - x)‖ := by
                simp [sub_eq_add_neg, add_assoc, add_left_comm]
          _ ≤ ‖F (v t) - F x - (A : E →L[ℝ] E) (v t - x)‖ +
                ‖(A : E →L[ℝ] E) (v t - x)‖ := norm_add_le _ _
          _ ≤ (γ : ℝ) * ω t * ‖v t - x‖ + ‖(A : E →L[ℝ] E) (v t - x)‖ := by
            gcongr
          _ = ‖(A : E →L[ℝ] E) (v t - x)‖ + (γ : ℝ) * ω t * ‖v t - x‖ := by
            ring
      calc
        ‖F (v t) - F x‖ ≤ ‖(A : E →L[ℝ] E) (v t - x)‖ + (γ : ℝ) * ω t * ‖v t - x‖ :=
          hupper_core
        _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖v t - x‖ + (γ : ℝ) * ω t * ‖v t - x‖ := by
          gcongr
          exact (A : E →L[ℝ] E).le_opNorm (v t - x)
        _ = (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) * ‖v t - x‖ := by
          ring
    have hcross :
        ((1 / μ) - (γ : ℝ) * ω t) * ‖F (v t) - F x‖ * ‖u t - x‖ ≤
          (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) * ‖F (u t) - F x‖ * ‖v t - x‖ := by
      have hcross_left :
          ((1 / μ) - (γ : ℝ) * ω t) * ‖F (v t) - F x‖ * ‖u t - x‖ ≤
            ‖F (u t) - F x‖ * ‖F (v t) - F x‖ := by
        have :=
          mul_le_mul_of_nonneg_right hlower (norm_nonneg (F (v t) - F x))
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hcross_right :
          ‖F (u t) - F x‖ * ‖F (v t) - F x‖ ≤
            (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) * ‖F (u t) - F x‖ * ‖v t - x‖ := by
        have :=
          mul_le_mul_of_nonneg_left hupper (norm_nonneg (F (u t) - F x))
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact hcross_left.trans hcross_right
    have hratio_real :
        ‖u t - x‖ / ‖v t - x‖ ≤
          ((‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) /
              ((1 / μ) - (γ : ℝ) * ω t)) *
            (‖F (u t) - F x‖ / ‖F (v t) - F x‖) := by
      let lower : ℝ := (1 / μ) - (γ : ℝ) * ω t
      let upper : ℝ := ‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t
      have hcross' :
          lower * ‖F (v t) - F x‖ * ‖u t - x‖ ≤
            upper * ‖F (u t) - F x‖ * ‖v t - x‖ := by
        simpa [lower, upper] using hcross
      have hlower_pos' : 0 < lower := by
        simpa [lower] using hlower_pos
      have hcross_div :
          lower * ‖F (v t) - F x‖ * (‖u t - x‖ / ‖v t - x‖) ≤
            upper * ‖F (u t) - F x‖ := by
        have hcross_div' :
            (lower * ‖F (v t) - F x‖ * ‖u t - x‖) / ‖v t - x‖ ≤
              upper * ‖F (u t) - F x‖ := by
          apply (div_le_iff₀ hv_norm_pos).2
          simpa [mul_comm, mul_left_comm, mul_assoc] using hcross'
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hcross_div'
      have hmain :
          ‖u t - x‖ / ‖v t - x‖ ≤
            (upper * ‖F (u t) - F x‖) / (lower * ‖F (v t) - F x‖) := by
        have hlf_pos : 0 < lower * ‖F (v t) - F x‖ := mul_pos hlower_pos' hFv_norm_pos
        apply (le_div_iff₀ hlf_pos).2
        simpa [mul_comm, mul_left_comm, mul_assoc] using hcross_div
      calc
        ‖u t - x‖ / ‖v t - x‖
            ≤ (upper * ‖F (u t) - F x‖) / (lower * ‖F (v t) - F x‖) := hmain
        _ = (upper / lower) * (‖F (u t) - F x‖ / ‖F (v t) - F x‖) := by
              field_simp [hlower_pos'.ne', hFv_norm_pos.ne']
    have hκ_nonneg : 0 ≤ κ t := by
      dsimp [κ]
      exact div_nonneg hupper_nonneg hlower_pos.le
    -- Convert the real ratio estimate into the ENNReal inequality used by `Filter.limsup`.
    dsimp [lhs, factor, rhs]
    calc
      ENNReal.ofReal (‖u t - x‖ / ‖v t - x‖)
          ≤ ENNReal.ofReal
              (((‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) /
                  ((1 / μ) - (γ : ℝ) * ω t)) *
                (‖F (u t) - F x‖ / ‖F (v t) - F x‖)) :=
            ENNReal.ofReal_le_ofReal hratio_real
      _ = ENNReal.ofReal
            ((‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * ω t) /
              ((1 / μ) - (γ : ℝ) * ω t)) *
            ENNReal.ofReal (‖F (u t) - F x‖ / ‖F (v t) - F x‖) := by
            rw [ENNReal.ofReal_mul hκ_nonneg]
  have hκ_tendsto : Tendsto κ l (nhds K) := by
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hκ_cont :
        ContinuousAt
          (fun r : ℝ ↦
            (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * r) /
              ((1 / μ) - (γ : ℝ) * r))
          0 := by
      exact
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.div
          ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt)
          (by simpa [hμ_ne] using one_div_ne_zero hμ_ne)
    have hκ_zero :
        (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * 0) / ((1 / μ) - (γ : ℝ) * 0) = K := by
      calc
        (‖(A : E →L[ℝ] E)‖ + (γ : ℝ) * 0) / ((1 / μ) - (γ : ℝ) * 0)
            = ‖(A : E →L[ℝ] E)‖ / (1 / μ) := by ring_nf
        _ = ‖(A : E →L[ℝ] E)‖ * μ := by
              field_simp [hμ_ne]
        _ = K := by rfl
    exact hκ_zero ▸ (hκ_cont.tendsto.comp (by simpa [ω] using hω))
  have hfactor_tendsto : Tendsto factor l (nhds (ENNReal.ofReal K)) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hκ_tendsto
  have hfactor_limsup : l.limsup factor = ENNReal.ofReal K := by
    exact Filter.Tendsto.limsup_eq hfactor_tendsto
  have hlhs_le :
      l.limsup lhs ≤ l.limsup (fun t ↦ factor t * rhs t) := by
    exact Filter.limsup_le_limsup hpointwise
  have hmul_le :
      l.limsup (fun t ↦ factor t * rhs t) ≤ ENNReal.ofReal K * l.limsup rhs := by
    have hmul_raw :
        l.limsup (factor * rhs) ≤ l.limsup factor * l.limsup rhs := by
      exact ENNReal.limsup_mul_le' (f := l) (u := factor) (v := rhs)
        (Or.inl (by
          rw [hfactor_limsup]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr hK_pos)))
        (Or.inl (by
          rw [hfactor_limsup]
          simp))
    have hmul :
        l.limsup (factor * rhs) ≤ ENNReal.ofReal K * l.limsup rhs := by
      simpa [hfactor_limsup] using hmul_raw
    change l.limsup (factor * rhs) ≤ ENNReal.ofReal K * l.limsup rhs
    exact hmul
  simpa [lhs, rhs, K, μ, ENNReal.ofReal_mul (norm_nonneg _)] using hlhs_le.trans hmul_le

end
