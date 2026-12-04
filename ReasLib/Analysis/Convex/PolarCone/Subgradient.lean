/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Subgradient
public import ReasLib.Analysis.Convex.PolarCone
import ReasLib.Analysis.Convex.RecessionCone.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Indicator subgradients of convex cones and their polars. -/

@[expose] public section

open scoped Topology Matrix

/-- The Euclidean polar cone of `K`, namely the vectors whose dot product with every point of `K`
is nonpositive. -/
def euclideanPolarCone {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {xStar | ∀ x ∈ K, dotProduct x xStar ≤ 0}

/-- A maximizer of `z ↦ ⟪z, xStar⟫` on a convex cone is orthogonal
to `xStar`. -/
private lemma dotProduct_eq_zero_of_mem_and_maximizes_on_cone
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) {x xStar : Fin n → ℝ}
    (hxK : x ∈ (K : Set (Fin n → ℝ)))
    (hMax : ∀ z ∈ (K : Set (Fin n → ℝ)), dotProduct z xStar ≤ dotProduct x xStar) :
    dotProduct x xStar = 0 := by
  have hzero_le : 0 ≤ dotProduct x xStar := by
    -- Compare `x` with the smaller positive multiple `(1 / 2) • x`.
    have hhalf :
        dotProduct ((1 / 2 : ℝ) • x) xStar ≤ dotProduct x xStar :=
      hMax ((1 / 2 : ℝ) • x) (K.smul_mem (by norm_num) hxK)
    have hhalf' : (1 / 2 : ℝ) * dotProduct x xStar ≤ dotProduct x xStar := by
      simpa [dotProduct_smul, smul_eq_mul] using hhalf
    linarith
  have hxx_le_zero : dotProduct x xStar ≤ 0 := by
    -- Compare `x` with the larger positive multiple `2 • x`.
    have hdouble :
        dotProduct ((2 : ℝ) • x) xStar ≤ dotProduct x xStar :=
      hMax ((2 : ℝ) • x) (K.smul_mem (by norm_num) hxK)
    have hdouble' : (2 : ℝ) * dotProduct x xStar ≤ dotProduct x xStar := by
      simpa [dotProduct_smul, smul_eq_mul] using hdouble
    linarith
  exact le_antisymm hxx_le_zero hzero_le

/-- Once the maximizing point is orthogonal to `xStar`, the same
maximality inequality forces `xStar` into the Euclidean polar cone. -/
private lemma mem_polar_of_maximizes
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) {x xStar : Fin n → ℝ}
    (hxK : x ∈ (K : Set (Fin n → ℝ)))
    (hMax : ∀ z ∈ (K : Set (Fin n → ℝ)), dotProduct z xStar ≤ dotProduct x xStar)
    (horth : dotProduct x xStar = 0) :
    xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) := by
  intro z hzK
  -- Evaluate maximality at `x + z ∈ K` and then cancel the vanishing `⟪x, xStar⟫` term.
  have hsum :
      dotProduct (x + z) xStar ≤ dotProduct x xStar :=
    hMax (x + z) (K.add_mem hxK hzK)
  have hsum' : dotProduct x xStar + dotProduct z xStar ≤ dotProduct x xStar := by
    simpa [dotProduct_add] using hsum
  simpa [horth] using hsum'

/-- Maximality of `z ↦ ⟪z, xStar⟫` on a convex cone is equivalent
to polar membership together with orthogonality at the maximizing point. -/
private lemma mem_and_maximizes_on_cone_iff_polar_and_orthogonality
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) (x xStar : Fin n → ℝ) :
    x ∈ (K : Set (Fin n → ℝ)) ∧
        (∀ z ∈ (K : Set (Fin n → ℝ)), dotProduct z xStar ≤ dotProduct x xStar) ↔
      x ∈ (K : Set (Fin n → ℝ)) ∧
        xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
          dotProduct x xStar = 0 := by
  constructor
  · rintro ⟨hxK, hMax⟩
    -- First isolate the orthogonality forced by cone scaling.
    have horth :
        dotProduct x xStar = 0 :=
      dotProduct_eq_zero_of_mem_and_maximizes_on_cone
        K hxK hMax
    -- Then use the additive cone structure to derive polar membership.
    have hxStarPolar :
        xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) :=
      mem_polar_of_maximizes
        K hxK hMax horth
    exact ⟨hxK, hxStarPolar, horth⟩
  · rintro ⟨hxK, hxStarPolar, horth⟩
    refine ⟨hxK, ?_⟩
    intro z hzK
    -- Polar membership already gives the required upper bound, and orthogonality identifies it
    -- with the value at the maximizing point.
    have hz_nonpos : dotProduct z xStar ≤ 0 := hxStarPolar z hzK
    simpa [horth] using hz_nonpos

/-- The indicator-function subgradient condition for a closed convex
cone is equivalent to primal membership, polar membership, and orthogonality. -/
lemma helperForCorollary_23_5_4_indicatorSubgradient_iff_mem_polar_orthogonal
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ))
    (hKne : (K : Set (Fin n → ℝ)).Nonempty)
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar ↔
      x ∈ (K : Set (Fin n → ℝ)) ∧
        xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
          dotProduct x xStar = 0 := by
  have hKconv : Convex ℝ (K : Set (Fin n → ℝ)) := by
    simpa using K.convex
  -- Pass through primal attainment, then specialize
  -- the cone geometry in a separate helper lemma.
  calc
    IsEuclideanSubgradientAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar ↔
        PrimalFenchelSupremumAttainedAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar :=
      indicatorSubgradient_iff_primalSupremumAttained
        (C := (K : Set (Fin n → ℝ))) hKne hKconv x xStar
    _ ↔ x ∈ (K : Set (Fin n → ℝ)) ∧
          ∀ z ∈ (K : Set (Fin n → ℝ)), dotProduct z xStar ≤ dotProduct x xStar :=
      indicatorPrimalSupremumAttained_iff_mem_and_maximizes
        (C := (K : Set (Fin n → ℝ))) hKne x xStar
    _ ↔ x ∈ (K : Set (Fin n → ℝ)) ∧
          xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
            dotProduct x xStar = 0 :=
      mem_and_maximizes_on_cone_iff_polar_and_orthogonality
        K x xStar

/-- The indicator-function subgradient condition on the Euclidean
polar cone is equivalent to the same primal/polar orthogonality condition. -/
private lemma polarIndicatorSubgradient_iff_mem_polar_orthogonal
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ))
    (hKne : (K : Set (Fin n → ℝ)).Nonempty)
    (hKclosed : IsClosed (K : Set (Fin n → ℝ))) (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt
        (extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ)))) xStar x ↔
      x ∈ (K : Set (Fin n → ℝ)) ∧
        xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
          dotProduct x xStar = 0 := by
  have hKconv : Convex ℝ (K : Set (Fin n → ℝ)) := by
    simpa using K.convex
  have hSupport :
      SupportFunction.coordinate (K : Set (Fin n → ℝ)) =
        extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ))) := by
    have hzero : (0 : Fin n → ℝ) ∈ (K : Set (Fin n → ℝ)) := by
      rw [← hKclosed.closure_eq]
      exact zero_mem_closure_of_pos_smul_closed hKne (fun _ hz _ ht => K.smul_mem ht hz)
    have hcone : IsCone (K : Set (Fin n → ℝ)) := by
      rw [isCone_iff_smul_mem]
      intro t ht z hz
      rcases ht.eq_or_lt with heq | hlt
      · rw [← heq, zero_smul]
        exact hzero
      · exact K.smul_mem hlt hz
    classical
    funext p
    change SupportFunction.support_function (K : Set (Fin n → ℝ))
        (dotProductEquiv ℝ (Fin n) p) = _
    rw [support_function_eq_indicatorFunction_polarCone _ hcone hzero]
    have hp : dotProductEquiv ℝ (Fin n) p ∈ polar_cone (K : Set (Fin n → ℝ)) ↔
        p ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) := by
      rw [mem_polar_cone]
      simp only [euclideanPolarCone, Set.mem_setOf_eq]
      constructor <;> intro hz z hzk
      · have h := hz z hzk
        change dotProduct p z ≤ 0 at h
        simpa only [dotProduct_comm p z] using h
      · change dotProduct p z ≤ 0
        simpa only [dotProduct_comm z p] using hz z hzk
    by_cases hm : p ∈ euclideanPolarCone (K : Set (Fin n → ℝ))
    · rw [extendedIndicator_of_mem (hp.mpr hm)]
      simp [extendedIndicator, hm]
    · rw [extendedIndicator_of_not_mem (mt hp.mp hm)]
      simp [extendedIndicator, hm]
  -- Use the characterization of support-function subgradients by maximizers.
  calc
    IsEuclideanSubgradientAt
        (extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ)))) xStar x ↔
      IsEuclideanSubgradientAt (SupportFunction.coordinate (K : Set (Fin n → ℝ))) xStar x := by
        simp [hSupport]
    _ ↔ x ∈ (K : Set (Fin n → ℝ)) ∧
          ∀ z ∈ (K : Set (Fin n → ℝ)), dotProduct z xStar ≤ dotProduct x xStar :=
      SupportFunction.coordinate_subgradient_iff_isMax
        (C := (K : Set (Fin n → ℝ))) hKne hKclosed hKconv xStar x
    _ ↔ x ∈ (K : Set (Fin n → ℝ)) ∧
          xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
            dotProduct x xStar = 0 :=
      mem_and_maximizes_on_cone_iff_polar_and_orthogonality
        K x xStar

/-- The primal and polar indicator subgradient conditions are equivalent and express
membership in the respective cones together with orthogonality. -/
theorem ConvexCone.indicator_subgradient_iff_polar
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ))
    (hKne : (K : Set (Fin n → ℝ)).Nonempty)
    (hKclosed : IsClosed (K : Set (Fin n → ℝ))) (x xStar : Fin n → ℝ) :
    (IsEuclideanSubgradientAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar ↔
      IsEuclideanSubgradientAt
        (extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ)))) xStar x) ∧
    (IsEuclideanSubgradientAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar ↔
      x ∈ (K : Set (Fin n → ℝ)) ∧
        xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
          dotProduct x xStar = 0) := by
  have hIndicator :
      IsEuclideanSubgradientAt (extendedIndicator (K : Set (Fin n → ℝ))) x xStar ↔
        x ∈ (K : Set (Fin n → ℝ)) ∧
          xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
            dotProduct x xStar = 0 :=
    helperForCorollary_23_5_4_indicatorSubgradient_iff_mem_polar_orthogonal
      K hKne x xStar
  have hPolar :
      IsEuclideanSubgradientAt
          (extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ)))) xStar x ↔
        x ∈ (K : Set (Fin n → ℝ)) ∧
          xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
            dotProduct x xStar = 0 :=
    polarIndicatorSubgradient_iff_mem_polar_orthogonal
      K hKne hKclosed x xStar
  -- Under nonemptiness, both sides of the corollary are the same orthogonality criterion.
  exact ⟨hIndicator.trans hPolar.symm, hIndicator⟩
