/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
public import ReasLib.Analysis.Convex.GradientLimits
public import ReasLib.Analysis.Convex.Subdifferential.NormalFace
import ReasLib.Analysis.Convex.SubdifferentialBounded
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.MetricSpace.Sequences

/-! Coordinate subgradients and limits of nearby gradients. -/

@[expose] public section

open Set Filter ReasLib
open scoped Topology Pointwise

namespace ERealConvex

private noncomputable def coordinateDual (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem coordinateDual_mem {n : ℕ} {f : (Fin n → ℝ) → EReal} {x u : Fin n → ℝ}
    (hf : IsJensenProperConvex f) :
    coordinateDual n u ∈ strongDualSubdifferential f x ↔
      u ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x := by
  obtain ⟨a, ha⟩ := hf.1.2
  have hd : (effective_domain f).Nonempty := ⟨a, mem_effective_domain_iff_ne_top.mpr ha⟩
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd]
  rfl

private theorem limit_subgradient {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsJensenProperConvex f) (hc : LowerSemicontinuous f)
    {xs gs : ℕ → Fin n → ℝ} {x g : Fin n → ℝ}
    (hmem : ∀ i, gs i ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (xs i))
    (hx : Tendsto xs atTop (𝓝 x)) (hg : Tendsto gs atTop (𝓝 g)) :
    g ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x :=
  (coordinateDual_mem hf).mp <|
    mem_strongDualSubdifferential_of_tendsto_subgradient_sequences f hc
      (fun i ↦ coordinateDual n (gs i)) xs (fun i ↦ (coordinateDual_mem hf).mpr (hmem i))
      ((coordinateDual n).continuous.continuousAt.tendsto.comp hg) hx

private theorem real_support {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsJensenProperConvex f) {x y g : Fin n → ℝ}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (hg : g ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) :
    (f x).toReal + dotProduct g (y - x) ≤ (f y).toReal := by
  have h := (mem_subgradientInequalitySet.mp hg) y
  rw [← EReal.coe_toReal (mem_effective_domain_iff_ne_top.mp hx) (hf.1.1 x),
    ← EReal.coe_toReal (mem_effective_domain_iff_ne_top.mp hy) (hf.1.1 y),
    ← EReal.coe_add, EReal.coe_le_coe_iff, dotProductEquiv_apply_apply] at h
  exact h

private theorem limit_subgradient_of_interior {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsJensenProperConvex f) {xs gs : ℕ → Fin n → ℝ} {x g : Fin n → ℝ}
    (hmem : ∀ i, gs i ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (xs i))
    (hx : x ∈ interior (effective_domain f))
    (hxs : Tendsto xs atTop (𝓝 x)) (hgs : Tendsto gs atTop (𝓝 g)) :
    g ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x := by
  have hproper := properConvexFunctionOn_univ_of_jensen f hf
  have hconv := (convexFunctionOn_univ_iff_is_convex_function f).mp hproper.1
  have hcont := (convex_function_toReal_locallyLipschitzOn_interior f hconv
    (fun y _ ↦ hf.1.1 y)).continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  have hreal := hcont.tendsto.comp hxs
  change dotProductEquiv ℝ (Fin n) g ∈ subgradientInequalitySet f x
  apply mem_subgradientInequalitySet.mpr
  intro y
  by_cases hy : y ∈ effective_domain f
  · rw [← EReal.coe_toReal (mem_effective_domain_iff_ne_top.mp (interior_subset hx)) (hf.1.1 x),
      ← EReal.coe_toReal (mem_effective_domain_iff_ne_top.mp hy) (hf.1.1 y),
      ← EReal.coe_add, EReal.coe_le_coe_iff, dotProductEquiv_apply_apply]
    have hpair : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct z.1 (y - z.2)) := by
      unfold dotProduct
      fun_prop
    have hlim := hpair.continuousAt.tendsto.comp (hgs.prodMk_nhds hxs)
    exact le_of_tendsto (hreal.add hlim) <|
      (hxs.eventually (isOpen_interior.mem_nhds hx)).mono fun i hi ↦
        real_support hf (interior_subset hi) hy (hmem i)
  · have htop : f y = ⊤ := by simpa [mem_effective_domain_iff_ne_top] using hy
    rw [htop]
    exact le_top

/-- Lower semicontinuity ensures that gradient limits represent supporting slopes. -/
theorem gradientLimits_subset_subgradientPreimage
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f) {x : Fin n → ℝ} :
    gradientLimitVectorsAt f x ⊆
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  rintro g ⟨xs, hdiff, hx, hg⟩
  exact limit_subgradient hf hf_closed
    (fun i ↦ ERealFunction.coordinateGradient_mem_subgradientPreimage
      (properConvexFunctionOn_univ_of_jensen f hf).1 (hdiff i)) hx hg

/-- At interior points, continuity on the effective-domain interior already ensures
that gradient limits represent supporting slopes. -/
theorem gradientLimits_subset_subgradientPreimage_of_interior
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    {x : Fin n → ℝ} (hx : x ∈ interior (effectiveDomain Set.univ f)) :
    gradientLimitVectorsAt f x ⊆
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  rintro g ⟨xs, hdiff, hxs, hg⟩
  rw [effectiveDomain_univ_eq_effective_domain] at hx
  exact limit_subgradient_of_interior hf
    (fun i ↦ ERealFunction.coordinateGradient_mem_subgradientPreimage
      (properConvexFunctionOn_univ_of_jensen f hf).1 (hdiff i)) hx hxs hg

/-- At an interior point, the closed convex hull of gradient limits consists of supporting slopes. -/
theorem closure_convexHull_gradientLimits_subset_subgradientPreimage_of_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    closure (convexHull Real (gradientLimitVectorsAt f x)) ⊆
      ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  let A : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    -- The closed/convex description of `∂f(x)` applies because `x` is finite.
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) (interior_subset hx),
        hproper.2.2 x (by simp)⟩
  have hAClosed : IsClosed A := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.1
  have hAConvex : Convex Real A := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.2.1
  have hLimitSubset :
      gradientLimitVectorsAt f x ⊆ A :=
    ERealConvex.gradientLimits_subset_subgradientPreimage
      (f := f) hf hf_closed
  have hHullSubset : convexHull Real (gradientLimitVectorsAt f x) ⊆ A := by
    -- Convexity of the target set upgrades the pointwise inclusion to the convex hull.
    exact (hAConvex.convexHull_subset_iff).2 hLimitSubset
  -- Closedness then absorbs the closure of that convex hull.
  exact closure_minimal hHullSubset hAClosed

/-- At an effective-domain point, the closed convex hull of gradient limits consists of supporting slopes. -/
theorem closure_convexHull_gradientLimits_subset_subgradientPreimage_of_mem_domain
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    closure (convexHull Real (gradientLimitVectorsAt f x)) ⊆
      ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  let A : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    -- Domain membership gives finiteness at `x`, and properness excludes `⊥`.
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) hx,
        hproper.2.2 x (by simp)⟩
  have hAClosed : IsClosed A := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.1
  have hAConvex : Convex Real A := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.2.1
  have hLimitSubset :
      gradientLimitVectorsAt f x ⊆ A :=
    ERealConvex.gradientLimits_subset_subgradientPreimage
      (f := f) hf hf_closed
  have hHullSubset : convexHull Real (gradientLimitVectorsAt f x) ⊆ A := by
    -- Convexity of `∂ f (x)` lifts the pointwise inclusion to the convex hull.
    exact (hAConvex.convexHull_subset_iff).2 hLimitSubset
  -- Closedness then absorbs the closure of the convex hull.
  exact closure_minimal hHullSubset hAClosed

/-- At an interior point, each vector in the closure of gradient limits gives a supporting slope. -/
theorem mem_subgradientPreimage_of_mem_closure_gradientLimits_of_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x q : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hq : q ∈ closure (gradientLimitVectorsAt f x)) :
    dotProductEquiv Real (Fin n) q ∈ subgradientInequalitySet f x := by
  have hqHull :
      q ∈ closure (convexHull Real (gradientLimitVectorsAt f x)) := by
    -- Passing from `S(x)` to its closed convex hull only uses `S(x) ⊆ conv S(x)`.
    exact
      closure_minimal
        (Set.Subset.trans
          (subset_convexHull Real (gradientLimitVectorsAt f x))
          subset_closure)
        isClosed_closure hq
  -- The interior hull theorem then upgrades the closure witness to a genuine subgradient.
  exact
    ERealConvex.closure_convexHull_gradientLimits_subset_subgradientPreimage_of_interior
      (f := f) hf hf_closed hx hqHull

/-- At an effective-domain point, each vector in the closure of gradient limits gives a supporting slope. -/
theorem mem_subgradientPreimage_of_mem_closure_gradientLimits_of_mem_domain
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x q : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hq : q ∈ closure (gradientLimitVectorsAt f x)) :
    dotProductEquiv Real (Fin n) q ∈ subgradientInequalitySet f x := by
  have hqHull :
      q ∈ closure (convexHull Real (gradientLimitVectorsAt f x)) := by
    -- The closed convex hull still contains `closure S(x)`.
    exact
      closure_minimal
        (Set.Subset.trans
          (subset_convexHull Real (gradientLimitVectorsAt f x))
          subset_closure)
        isClosed_closure hq
  -- Apply the domain-point hull inclusion from the forward half of Theorem 25.6.
  exact
    ERealConvex.closure_convexHull_gradientLimits_subset_subgradientPreimage_of_mem_domain
      (f := f) hf hf_closed hx hqHull

private theorem bounded_subgradientPreimages {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsJensenProperConvex f) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ interior (effective_domain f)) :
    Bornology.IsBounded (⋃ x ∈ K, (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  have hb := subdifferential_biUnion_isBounded_of_isCompact_subset_interior
    (f := f) (X := K) (fun x _ ↦ hf.1.1 x)
    ((convexFunctionOn_univ_iff_is_convex_function f).mp
      (properConvexFunctionOn_univ_of_jensen f hf).1) hK hKU
  apply ((coordinateDual n).symm.lipschitz.isBounded_image hb).subset
  intro g hg
  obtain ⟨x, hx, hg⟩ := Set.mem_iUnion₂.mp hg
  exact ⟨coordinateDual n g, Set.mem_iUnion₂.mpr ⟨x, hx, (coordinateDual_mem hf).mpr hg⟩,
    (coordinateDual n).symm_apply_apply g⟩

private theorem subgradientPreimage_subset_add_closedBall_near {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf : IsJensenProperConvex f)
    {x : Fin n → ℝ} (hx : x ∈ interior (effective_domain f)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃z : Fin n → ℝ⦄, z ∈ Metric.closedBall x δ →
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f z) ⊆
        Set.image2 (fun u v : Fin n → ℝ ↦ u + v)
          ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)
          (Metric.closedBall (0 : Fin n → ℝ) ε) := by
  classical
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let K := Metric.closedBall x (r / 2)
  have hKU : K ⊆ interior (effective_domain f) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  by_contra h
  simp only [Set.subset_def] at h
  push Not at h
  let δ : ℕ → ℝ := fun i ↦ min (r / 2) (1 / ((i : ℝ) + 1))
  have hδ : ∀ i, 0 < δ i := fun i ↦ lt_min (half_pos hr) (by positivity)
  choose z hz g hg hbad using fun i ↦ h (δ i) (hδ i)
  have hzK (i : ℕ) : z i ∈ K := (Metric.closedBall_subset_closedBall (min_le_left _ _)) (hz i)
  have hzt : Tendsto z atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun i ↦ (Metric.mem_closedBall.mp (hz i)).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p, _, k, hk, hpk⟩ := tendsto_subseq_of_bounded
    (bounded_subgradientPreimages hf (isCompact_closedBall x (r / 2)) hKU)
    (fun i ↦ Set.mem_iUnion₂.mpr ⟨z i, hzK i, hg i⟩)
  have hp := limit_subgradient_of_interior hf (fun i ↦ hg (k i)) hx
    (hzt.comp hk.tendsto_atTop) hpk
  obtain ⟨j, hj⟩ := (hpk.eventually (Metric.closedBall_mem_nhds p hε)).exists
  apply hbad (k j)
  refine ⟨p, hp, g (k j) - p, ?_, by abel_nf⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Function.comp_apply] using hj

private theorem tendsto_ray {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) :
    Tendsto (fun i : ℕ ↦ x + (s / ((i : ℝ) + 1)) • y) atTop (𝓝 x) := by
  have hinv : Tendsto (fun i : ℕ ↦ (((i : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hscale : Tendsto (fun i : ℕ ↦ s / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul s
  simpa using tendsto_const_nhds.add (hscale.smul_const y)

/-- Shrinking coordinate subdifferentials along a converging interior sequence produce a gradient limit. -/
theorem mem_gradientLimits_of_eventually_small_subdiff
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    {x p : Fin n → Real}
    (q : ℕ → Fin n → Real)
    (hqInt : ∀ i : ℕ,
      q i ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hqTendsto : Filter.Tendsto q Filter.atTop (nhds x))
    (hqSmall :
      ∀ ε : Real, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0,
        ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (q i)) ⊆
          Set.image2 (fun u v : Fin n → Real ↦ u + v)
            ({p} : Set (Fin n → Real))
            (Metric.closedBall (0 : Fin n → Real) ε)) :
    p ∈ gradientLimitVectorsAt f x := by
  classical
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let U : Set (Fin n → Real) := interior domf
  let D : Set (Fin n → Real) := {z | z ∈ U ∧ ERealFunction.CoordinateDifferentiableAt f z}
  let εSeq : ℕ → Real := fun i ↦ 1 / ((i : Real) + 1)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hDense :
      U ⊆ closure D := by
    -- Theorem 25.5 gives dense differentiability on the interior of the effective domain.
    exact (ERealFunction.differentiabilitySet_dense_null_and_continuous_gradient f hproper).1
  have hεpos : ∀ i : ℕ, 0 < εSeq i := by
    intro i
    dsimp [εSeq]
    positivity
  choose N hN using fun i : ℕ ↦ hqSmall (εSeq i) (hεpos i)
  let k : ℕ → ℕ := fun i ↦ max i (N i)
  have hk_ge : ∀ i : ℕ, i ≤ k i := by
    intro i
    exact le_max_left _ _
  have hk_tendsto : Filter.Tendsto k Filter.atTop Filter.atTop :=
    by
      refine (Filter.tendsto_atTop).2 ?_
      intro b
      exact (Filter.eventually_atTop).2 ⟨b, fun a ha ↦ le_trans ha (hk_ge a)⟩
  have hqkInt : ∀ i : ℕ, q (k i) ∈ U := by
    intro i
    simpa [U, domf] using hqInt (k i)
  have hqkTendsto :
      Filter.Tendsto (fun i : ℕ ↦ q (k i)) Filter.atTop (nhds x) :=
    hqTendsto.comp hk_tendsto
  have hqkSmall :
      ∀ i : ℕ,
        ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (q (k i))) ⊆
          Set.image2 (fun u v : Fin n → Real ↦ u + v)
            ({p} : Set (Fin n → Real))
            (Metric.closedBall (0 : Fin n → Real) (εSeq i)) := by
    intro i
    exact hN i (k i) (le_max_right _ _)
  choose δ hδpos hδsub using
    fun i : ℕ ↦
      subgradientPreimage_subset_add_closedBall_near hf
        (by simpa only [U, domf, effectiveDomain_univ_eq_effective_domain] using hqkInt i) (εSeq i) (hεpos i)
  have hzExists :
      ∀ i : ℕ,
        ∃ z : Fin n → Real,
          z ∈ D ∧ dist z (q (k i)) < min (δ i) (εSeq i) := by
    intro i
    have hqClosure : q (k i) ∈ closure D := hDense (hqkInt i)
    rw [Metric.mem_closure_iff] at hqClosure
    rcases hqClosure (min (δ i) (εSeq i)) (lt_min (hδpos i) (hεpos i)) with ⟨z, hzD, hzdist⟩
    refine ⟨z, hzD, ?_⟩
    simpa [dist_comm] using hzdist
  choose zSeq hzSeq_mem hzSeq_dist using hzExists
  have hzSeq_data :
      ∀ i : ℕ, zSeq i ∈ U ∧ ERealFunction.CoordinateDifferentiableAt f (zSeq i) := by
    intro i
    simpa [D] using hzSeq_mem i
  let hdiff : ∀ i : ℕ, ERealFunction.CoordinateDifferentiableAt f (zSeq i) := fun i ↦ (hzSeq_data i).2
  have hzGradMem :
      ∀ i : ℕ,
        ERealFunction.coordinateGradientAt (hdiff i) ∈
          ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (zSeq i)) := by
    intro i
    exact ERealFunction.coordinateGradient_mem_subgradientPreimage hfConv (hdiff i)
  have hzBall :
      ∀ i : ℕ, zSeq i ∈ Metric.closedBall (q (k i)) (δ i) := by
    intro i
    change dist (zSeq i) (q (k i)) ≤ δ i
    exact le_of_lt (lt_of_lt_of_le (hzSeq_dist i) (min_le_left _ _))
  have hzNearSub :
      ∀ i : ℕ,
        ERealFunction.coordinateGradientAt (hdiff i) ∈
          Set.image2 (fun u v : Fin n → Real ↦ u + v)
            ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (q (k i)))
            (Metric.closedBall (0 : Fin n → Real) (εSeq i)) := by
    intro i
    exact hδsub i (hzBall i) (hzGradMem i)
  have hGradDistLe :
      ∀ i : ℕ, dist (ERealFunction.coordinateGradientAt (hdiff i)) p ≤ 2 * εSeq i := by
    intro i
    rcases hzNearSub i with ⟨u, hu, v, hv, huv⟩
    rcases hqkSmall i hu with ⟨u0, hu0, w, hw, huw⟩
    have hu0Eq : u0 = p := Set.mem_singleton_iff.1 hu0
    have hwNorm : ‖w‖ ≤ εSeq i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hvNorm : ‖v‖ ≤ εSeq i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hEq :
        ERealFunction.coordinateGradientAt (hdiff i) - p = w + v := by
      rw [huv.symm, huw.symm, hu0Eq]
      change ((p + w) + v) - p = w + v
      abel_nf
    calc
      dist (ERealFunction.coordinateGradientAt (hdiff i)) p = ‖w + v‖ := by
        rw [dist_eq_norm, hEq]
      _ ≤ ‖w‖ + ‖v‖ := norm_add_le _ _
      _ ≤ εSeq i + εSeq i := add_le_add hwNorm hvNorm
      _ = 2 * εSeq i := by ring
  have hInvTendsto :
      Filter.Tendsto (fun i : ℕ ↦ (((i : Real) + 1)⁻¹)) Filter.atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hεTendsto :
      Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
    simpa [εSeq, one_div, one_mul, Function.comp] using hInvTendsto
  have hzDistTendsto :
      Filter.Tendsto (fun i : ℕ ↦ dist (zSeq i) x) Filter.atTop (nhds 0) := by
    have hqDistTendsto :
        Filter.Tendsto (fun i : ℕ ↦ dist (q (k i)) x) Filter.atTop (nhds 0) := by
      simpa using
        hqkTendsto.dist (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ x) Filter.atTop (nhds x))
    have hUpper :
        Filter.Tendsto (fun i : ℕ ↦ εSeq i + dist (q (k i)) x) Filter.atTop (nhds 0) :=
      by simpa using hεTendsto.add hqDistTendsto
    refine squeeze_zero (fun i ↦ dist_nonneg) ?_ hUpper
    intro i
    calc
      dist (zSeq i) x ≤ dist (zSeq i) (q (k i)) + dist (q (k i)) x := dist_triangle _ _ _
      _ ≤ εSeq i + dist (q (k i)) x := by
        exact add_le_add
          (le_of_lt (lt_of_lt_of_le (hzSeq_dist i) (min_le_right _ _))) le_rfl
  have hzSeqTendsto :
      Filter.Tendsto zSeq Filter.atTop (nhds x) :=
    tendsto_iff_dist_tendsto_zero.2 hzDistTendsto
  have hTwoεTendsto :
      Filter.Tendsto (fun i : ℕ ↦ 2 * εSeq i) Filter.atTop (nhds 0) :=
    by simpa using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (2 : Real)) Filter.atTop (nhds 2)).mul
        hεTendsto
  have hGradTendsto :
      Filter.Tendsto (fun i : ℕ ↦ ERealFunction.coordinateGradientAt (hdiff i)) Filter.atTop (nhds p) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun i ↦ dist_nonneg) hGradDistLe hTwoεTendsto
  -- The dense differentiability selections now realize `p` as an actual gradient limit at `x`.
  exact ⟨zSeq, hdiff, hzSeqTendsto, hGradTendsto⟩

/-- A singleton normal face in a nonzero direction gives an interior normalized ray along which all
coordinate subgradients eventually lie in any prescribed closed ball about its unique member. -/
theorem eventually_subdiff_subset_ball_on_normalizedRay
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x y p : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hy : y ≠ 0)
    (hFace : subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real))) :
    ∃ s : Real, 0 < s ∧
      (∀ i : ℕ,
        x + (s / ((i : Real) + 1)) • (‖y‖⁻¹ • y) ∈
          interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) ∧
      (∀ ε : Real, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0,
        ((dotProductEquiv Real (Fin n)) ⁻¹'
            subgradientInequalitySet f (x + (s / ((i : Real) + 1)) • (‖y‖⁻¹ • y))) ⊆
          Set.image2 (fun u v : Fin n → Real ↦ u + v)
            ({p} : Set (Fin n → Real))
            (Metric.closedBall (0 : Fin n → Real) ε)) := by
  classical
  let U := interior (effective_domain f)
  have hxU : x ∈ U := by
    simpa only [U, effectiveDomain_univ_eq_effective_domain] using hx
  let v := ‖y‖⁻¹ • y
  have hvnorm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (norm_pos_iff.mpr hy)).le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hvFace : subdifferentialNormalFaceAt f x v = {p} :=
    (normalFace_pos_smul f (inv_pos.mpr (norm_pos_iff.mpr hy))).trans hFace
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxU)
  let s := r / 2
  have hs : 0 < s := half_pos hr
  let t (i : ℕ) : ℝ := s / ((i : ℝ) + 1)
  let q (i : ℕ) : Fin n → ℝ := x + t i • v
  have ht (i : ℕ) : 0 < t i := div_pos hs (by positivity)
  have hqK (i : ℕ) : q i ∈ Metric.closedBall x s := by
    have hden : 1 ≤ (i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg i)
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x + t i • v - x‖ ≤ s
    rw [add_sub_cancel_left, norm_smul, hvnorm, mul_one, Real.norm_of_nonneg (ht i).le]
    exact div_le_self hs.le hden
  have hKU : Metric.closedBall x s ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hqU (i : ℕ) : q i ∈ U := hKU (hqK i)
  have hqt : Tendsto q atTop (𝓝 x) := tendsto_ray x v s
  refine ⟨s, hs, fun i ↦ ?_, ?_⟩
  · simpa only [effectiveDomain_univ_eq_effective_domain] using hqU i
  intro ε hε
  by_contra h
  simp only [Set.subset_def] at h
  push Not at h
  choose k hk g hg hbad using h
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨u, _, j, hj, hu⟩ := tendsto_subseq_of_bounded
    (bounded_subgradientPreimages hf (isCompact_closedBall x s) hKU)
    (fun i ↦ Set.mem_iUnion₂.mpr ⟨q (k i), hqK (k i), hg i⟩)
  have huSub := limit_subgradient hf hf_closed (fun i ↦ hg (j i))
    (hqt.comp (hkt.comp hj.tendsto_atTop)) hu
  have huFace : u ∈ subdifferentialNormalFaceAt f x v := by
    refine ⟨huSub, ?_⟩
    intro z hz
    have hpair (i : ℕ) : dotProduct z v ≤ dotProduct (g i) v := by
      have hzineq := real_support hf (interior_subset hxU) (interior_subset (hqU (k i))) hz
      have hgineq := real_support hf (interior_subset (hqU (k i))) (interior_subset hxU) (hg i)
      have hqsub : q (k i) - x = t (k i) • v := add_sub_cancel_left _ _
      have hxsub : x - q (k i) = -(t (k i) • v) := by rw [← hqsub, neg_sub]
      rw [hqsub, dotProduct_smul, smul_eq_mul] at hzineq
      rw [hxsub, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hgineq
      apply (mul_le_mul_iff_right₀ (ht (k i))).mp
      linarith
    have hcont : Continuous (fun w : Fin n → ℝ ↦ dotProduct w v) := by
      unfold dotProduct
      fun_prop
    have hle : dotProduct z v ≤ dotProduct u v :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hcont.continuousAt.tendsto.comp hu)
        (fun i ↦ hpair (j i))
    rw [dotProduct_sub, sub_nonpos]
    simpa only [dotProduct_comm v] using hle
  have hup : u = p := Set.mem_singleton_iff.mp (hvFace ▸ huFace)
  obtain ⟨i, hi⟩ := (hu.eventually (Metric.closedBall_mem_nhds u hε)).exists
  apply hbad (j i)
  refine ⟨p, by simp, g (j i) - p, ?_, by abel_nf⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, hup, Function.comp_apply] using hi

/-- The unique member of a normal face at an interior point is a gradient limit. -/
theorem mem_gradientLimits_of_singleton_normalFace
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x y p : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hFace : subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real))) :
    p ∈ gradientLimitVectorsAt f x := by
  by_cases hy : y = 0
  · have hFaceZero :
        ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) =
          ({p} : Set (Fin n → Real)) := by
      simpa [hy, subdifferentialNormalFaceAt, Set.preimage] using hFace
    -- When `y = 0`, the whole Euclideanized subdifferential fiber is already the singleton `{p}`.
    exact
      ERealConvex.mem_gradientLimits_of_eventually_small_subdiff
        (f := f) hf (x := x) (p := p) (q := fun _ : ℕ ↦ x)
        (hqInt := fun _ ↦ hx)
        (hqTendsto := tendsto_const_nhds)
        (hqSmall := by
          intro ε hε
          refine ⟨0, ?_⟩
          intro i _hi u hu
          have huEq : u = p := by
            exact Set.mem_singleton_iff.1 (by simpa [hFaceZero] using hu)
          refine ⟨p, by simp, 0, ?_, ?_⟩
          · simpa [Metric.mem_closedBall, dist_eq_norm] using (show ‖(0 : Fin n → Real)‖ ≤ ε by
              simp [le_of_lt hε])
          · simp [huEq])
  · rcases
      ERealConvex.eventually_subdiff_subset_ball_on_normalizedRay
        (f := f) hf hf_closed hx hy hFace with
      ⟨s, hs_pos, hqInt, hqSmall⟩
    -- Along the normalized interior ray, dense differentiability turns the shrinking
    -- singleton-ball control into an actual gradient-limit sequence.
    exact
      ERealConvex.mem_gradientLimits_of_eventually_small_subdiff
        (f := f) hf (x := x) (p := p)
        (q := fun i : ℕ ↦ x + (s / ((i : Real) + 1)) • (‖y‖⁻¹ • y))
        (hqInt := hqInt)
        (hqTendsto := tendsto_ray x (‖y‖⁻¹ • y) s)
        (hqSmall := hqSmall)

/-- Adding a domain normal to the closed convex hull of the gradient limits yields a coordinate supporting slope. -/
lemma closure_convexHull_gradientLimits_add_domainNormal_subset
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    (hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    closure (convexHull Real (gradientLimitVectorsAt f x)) +
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x) ⊆
      ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  intro y hy
  rcases Set.mem_add.1 hy with ⟨u, hu, v, hv, rfl⟩
  have huSub :
      u ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) :=
    ERealConvex.closure_convexHull_gradientLimits_subset_subgradientPreimage_of_mem_domain
      (f := f) hf hf_closed hx hu
  exact
    add_domainNormal_mem_subgradientPreimage
      (f := f) hf hdom hx huSub hv

/-- At an interior domain point, every exposed supporting slope lies in the closure of the gradient limits. -/
lemma exposedPoints_subset_closure_gradientLimits_of_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    (((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x).exposedPoints ℝ) ⊆
      closure (gradientLimitVectorsAt f x) := by
  let C : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    -- subdifferential fiber by directional-derivative inequalities.
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) (interior_subset hx),
        hproper.2.2 x (by simp)⟩
  have hCconv : Convex Real C := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.2.1
  intro p hp
  have hpExposed :
      IsExposedPoint C p := by
    rw [exposed_point_def] at hp
    rcases hp with ⟨hpC, l, hl⟩
    refine ⟨hCconv, ?_, ⟨l, ?_⟩⟩
    · intro q hq
      rcases Set.mem_singleton_iff.1 hq with rfl
      exact hpC
    · ext q
      constructor
      · intro hq
        have hqEq : q = p := Set.mem_singleton_iff.1 hq
        refine (mem_maximizers_iff (C := C) (h := l) (x := q)).2 ?_
        refine ⟨hqEq ▸ hpC, ?_⟩
        intro v hv
        simpa [hqEq] using (hl v hv).1
      · intro hq
        have hqData := (mem_maximizers_iff (C := C) (h := l) (x := q)).1 hq
        apply Set.mem_singleton_iff.2
        exact (hl q hqData.1).2 (hqData.2 p hpC)
  rcases
      (ERealConvex.isExposedPoint_subgradientPreimage_iff_exists_directionalGradient
        (f := f) hf hx).1 (by simpa [C] using hpExposed) with
    ⟨y, hdiff, hgrad⟩
  have hFaceSingleton :
      subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real)) :=
    ERealConvex.normalFace_eq_singleton_of_differentiable
      (f := f) hf hx hdiff hgrad
  have hpGradLimit :
      p ∈ gradientLimitVectorsAt f x :=
    ERealConvex.mem_gradientLimits_of_singleton_normalFace
      (f := f) hf hf_closed hx hFaceSingleton
  -- The singleton-face reduction now produces an actual gradient-limit vector, hence certainly a
  -- point of the closure of the gradient-limit set.
  exact subset_closure hpGradLimit

/-- If a positive ray enters the interior of the effective domain, the unique member of its
normal face is a gradient limit. -/
theorem mem_gradientLimits_of_singleton_normalFace_of_ray
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f) {x y p : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hray : ∃ t : ℝ, 0 < t ∧
      x + t • y ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))
    (hFace : subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → ℝ))) :
    p ∈ gradientLimitVectorsAt f x := by
  rw [effectiveDomain_univ_eq_effective_domain] at hx hray
  obtain ⟨s, hs, hsInt⟩ := hray
  let U := interior (effective_domain f)
  let z := x + s • y
  let t (i : ℕ) : ℝ := s / ((i : ℝ) + 1)
  let q (i : ℕ) : Fin n → ℝ := x + t i • y
  have ht (i : ℕ) : 0 < t i := div_pos hs (by positivity)
  have hts (i : ℕ) : t i ≤ s :=
    div_le_self hs.le (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using (properConvexFunctionOn_univ_of_jensen f hf).1
  have hDomConv : Convex ℝ (effective_domain f) := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact effectiveDomain_convex hconv
  have hqU (i : ℕ) : q i ∈ U := by
    have ha : 0 < t i / s := div_pos (ht i) hs
    have hb : 0 ≤ 1 - t i / s := sub_nonneg.mpr ((div_le_one hs).mpr (hts i))
    have hcombo := hDomConv.combo_interior_closure_mem_interior
      (x := z) (y := x) hsInt (subset_closure hx) ha hb (by ring)
    convert hcombo using 1
    ext j
    simp [q, z, Pi.smul_apply]
    field_simp [hs.ne']
    <;> ring
  have hqT : Tendsto q atTop (𝓝 x) := tendsto_ray x y s
  have hpFace : p ∈ subdifferentialNormalFaceAt f x y := hFace ▸ Set.mem_singleton p
  have hpSub : p ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x := hpFace.1
  have hpair (i : ℕ) {u g : Fin n → ℝ}
      (hu : u ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)
      (hg : g ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (q i)) :
      dotProduct u y ≤ dotProduct g y := by
    have huineq := real_support hf hx (interior_subset (hqU i)) hu
    have hgineq := real_support hf (interior_subset (hqU i)) hx hg
    have hqsub : q i - x = t i • y := add_sub_cancel_left _ _
    have hxsub : x - q i = -(t i • y) := by rw [← hqsub, neg_sub]
    rw [hqsub, dotProduct_smul, smul_eq_mul] at huineq
    rw [hxsub, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hgineq
    exact (mul_le_mul_iff_right₀ (ht i)).mp (by linarith)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hsInt)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hball : Metric.closedBall z r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hconvReal := (convexFunctionOn_univ_iff_is_convex_function f).mp
    (properConvexFunctionOn_univ_of_jensen f hf).1
  have hcont := (convex_function_toReal_locallyLipschitzOn_interior f hconvReal
    (fun w _ ↦ hf.1.1 w)).continuousOn
  obtain ⟨w, _, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, Metric.mem_closedBall_self hr.le⟩ (hcont.mono hball)
  let M := max 0 (((f w).toReal - (f x).toReal - s * dotProduct p y) / r)
  have hM : 0 ≤ M := le_max_left _ _
  have hbound (i : ℕ) (g : Fin n → ℝ)
      (hg : g ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (q i)) :
      g ∈ Metric.closedBall (0 : Fin n → ℝ) M := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    have htest (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) : dotProduct g v ≤ M := by
      let a := z + r • v
      have ha : a ∈ Metric.closedBall z r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖z + r • v - z‖ ≤ r
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        simpa using mul_le_mul_of_nonneg_left hv hr.le
      have hqlower := real_support hf hx (interior_subset (hqU i)) hpSub
      have hqsub : q i - x = t i • y := add_sub_cancel_left _ _
      rw [hqsub, dotProduct_smul, smul_eq_mul] at hqlower
      have hga := real_support hf (interior_subset (hqU i)) (interior_subset (hball ha)) hg
      have hdiff : a - q i = (s - t i) • y + r • v := by
        simp [a, z, q, sub_smul]
        abel
      rw [hdiff, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hga
      have hprod := mul_le_mul_of_nonneg_left (hpair i hpSub hg) (sub_nonneg.mpr (hts i))
      have htop : (f a).toReal ≤ (f w).toReal := hmax ha
      have hdot : r * dotProduct g v ≤ (f w).toReal - (f x).toReal - s * dotProduct p y := by
        linarith
      exact ((le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hdot)).trans (le_max_right _ _)
    let e : Fin n → ℝ := Pi.single j 1
    have hsingle : ‖e‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hk : k = j
      · subst k
        simp [e]
      · simp [e, Pi.single_eq_of_ne hk]
    have hpos := htest e hsingle
    have hneg := htest (-e) (by simpa only [norm_neg] using hsingle)
    exact ⟨by simpa [e, dotProduct_neg, dotProduct_single] using neg_le_neg hneg,
      by simpa [e, dotProduct_single] using hpos⟩
  refine mem_gradientLimits_of_eventually_small_subdiff f hf q ?_ hqT ?_
  · simpa only [effectiveDomain_univ_eq_effective_domain] using hqU
  intro ε hε
  by_contra h
  simp only [Set.subset_def] at h
  push Not at h
  choose k hk g hg hbad using h
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨u, _, j, hj, hu⟩ := tendsto_subseq_of_bounded
    (isCompact_closedBall (0 : Fin n → ℝ) M).isBounded (fun i ↦ hbound (k i) (g i) (hg i))
  have huSub := limit_subgradient hf hf_closed (fun i ↦ hg (j i))
    (hqT.comp (hkt.comp hj.tendsto_atTop)) hu
  have huFace : u ∈ subdifferentialNormalFaceAt f x y := by
    refine ⟨huSub, ?_⟩
    intro v hv
    have hdotCont : Continuous (fun w : Fin n → ℝ ↦ dotProduct w y) := by
      unfold dotProduct
      fun_prop
    have hle : dotProduct v y ≤ dotProduct u y :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hdotCont.continuousAt.tendsto.comp hu)
        (fun i ↦ hpair (k (j i)) hv (hg (j i)))
    rw [dotProduct_sub, sub_nonpos]
    simpa only [dotProduct_comm y] using hle
  have hup : u = p := Set.mem_singleton_iff.mp (hFace ▸ huFace)
  obtain ⟨i, hi⟩ := (hu.eventually (Metric.closedBall_mem_nhds u hε)).exists
  apply hbad (j i)
  refine ⟨p, by simp, g (j i) - p, ?_, by abel_nf⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, hup, Function.comp_apply] using hi

/-- A compact convex set of real coordinate vectors is the closed convex hull of its exposed
points. -/
private theorem closure_convexHull_exposedPoints_of_isCompact {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hconv : Convex ℝ C) :
    closure (convexHull ℝ (C.exposedPoints ℝ)) = C := by
  apply Set.Subset.antisymm
    (closure_minimal (convexHull_min exposedPoints_subset hconv) hC.isClosed)
  intro x hx
  by_contra hnot
  obtain ⟨l, a, hsep, hxa⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hnot
  let Q (z : Fin n → ℝ) : ℝ := dotProduct z z
  have hQ : Continuous Q := by
    unfold Q dotProduct
    fun_prop
  have hQnonneg (z : Fin n → ℝ) : 0 ≤ Q z := by
    unfold Q dotProduct
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  obtain ⟨q, hq, hqmax⟩ := hC.exists_isMaxOn ⟨x, hx⟩ hQ.continuousOn
  let ε := (l x - a) / (Q q + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hxa) (by linarith [hQnonneg q])
  have hεeq : ε * (Q q + 1) = l x - a :=
    div_mul_cancel₀ _ (by linarith [hQnonneg q])
  obtain ⟨p, hp, hpmax⟩ := hC.exists_isMaxOn ⟨x, hx⟩
    (l.continuous.add (continuous_const.mul hQ)).continuousOn
  have hpmax' (z : Fin n → ℝ) (hz : z ∈ C) :
      l z + ε * Q z ≤ l p + ε * Q p := hpmax hz
  have hpExp : p ∈ C.exposedPoints ℝ := by
    rw [exposed_point_def]
    refine ⟨hp, l + (2 * ε) • ((dotProductEquiv ℝ (Fin n)) p).toContinuousLinearMap, ?_⟩
    intro z hz
    have hdiff : Q (z - p) = Q z - 2 * dotProduct p z + Q p := by
      simp only [Q, sub_dotProduct, dotProduct_sub]
      rw [dotProduct_comm z p]
      ring
    have hbound : l z + (2 * ε) * dotProduct p z + ε * Q (z - p) ≤
        l p + (2 * ε) * dotProduct p p := by
      rw [hdiff]
      change l z + (2 * ε) * dotProduct p z + ε * (Q z - 2 * dotProduct p z + Q p)
        ≤ l p + (2 * ε) * Q p
      linarith [hpmax' z hz]
    change (l z + (2 * ε) * dotProduct p z ≤ l p + (2 * ε) * dotProduct p p) ∧
      (l p + (2 * ε) * dotProduct p p ≤ l z + (2 * ε) * dotProduct p z → z = p)
    refine ⟨by linarith [mul_nonneg hε.le (hQnonneg (z - p))], ?_⟩
    intro h
    have hzero : Q (z - p) = 0 := by
      have hm : ε * Q (z - p) ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hm hε) (hQnonneg _)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)
  have hpa : l p < a := hsep p (subset_closure (subset_convexHull ℝ _ hpExp))
  have hpQ : Q p ≤ Q q := hqmax hp
  have hpx := hpmax' x hx
  nlinarith [mul_nonneg hε.le (hQnonneg x),
    mul_le_mul_of_nonneg_left hpQ hε.le]

/-- At an interior domain point, approximation of exposed slopes by gradient limits yields the closed convex hull formula. -/
lemma subgradientPreimage_eq_closure_convexHull_of_exposed
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hExposed :
      ∀ p : Fin n → Real,
        p ∈ ((((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x).exposedPoints ℝ)) →
          p ∈ closure (gradientLimitVectorsAt f x)) :
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) =
      closure (convexHull Real (gradientLimitVectorsAt f x)) := by
  let C : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  let S : Set (Fin n → Real) := gradientLimitVectorsAt f x
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) (interior_subset hx),
        hproper.2.2 x (by simp)⟩
  have hCclosed : IsClosed C := by
    -- The Euclideanized subdifferential is closed.
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.1
  have hCconv : Convex Real C := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.2.1
  have hCbdd : Bornology.IsBounded C :=
    (ERealConvex.subgradientPreimage_nonempty_bounded_of_interior f hf hx).2
  have hCcompact : IsCompact C := Metric.isCompact_of_isClosed_isBounded hCclosed hCbdd
  have hForward : closure (convexHull ℝ S) ⊆ C :=
    ERealConvex.closure_convexHull_gradientLimits_subset_subgradientPreimage_of_interior f hf hf_closed hx
  apply Set.Subset.antisymm ?_ hForward
  have hClosureSubset : closure S ⊆ closure (convexHull ℝ S) :=
    closure_minimal ((subset_convexHull ℝ S).trans subset_closure) isClosed_closure
  have hExposedSubset : C.exposedPoints ℝ ⊆ closure (convexHull ℝ S) :=
    fun p hp ↦ hClosureSubset (hExposed p hp)
  rw [← closure_convexHull_exposedPoints_of_isCompact hCcompact hCconv]
  exact closure_minimal (convexHull_min hExposedSubset (convex_convexHull ℝ S).closure)
    isClosed_closure

/-- At an interior domain point, the set of coordinate supporting slopes is the closed convex hull of the gradient limits. -/
lemma subgradientPreimage_eq_closure_convexHull_gradientLimits
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) =
      closure (convexHull Real (gradientLimitVectorsAt f x)) := by
  exact
    subgradientPreimage_eq_closure_convexHull_of_exposed
      (f := f) hf hf_closed hx
      (hExposed :=
        exposedPoints_subset_closure_gradientLimits_of_interior
          (f := f) hf hf_closed hx)

end ERealConvex
