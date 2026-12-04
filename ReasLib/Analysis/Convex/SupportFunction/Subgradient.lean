/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.Conjugate.Homogeneity

/-! Subgradients of coordinate support functions and indicators. -/

@[expose] public section

open scoped Topology Matrix

/-- The support-function subgradient condition transports through the
indicator/support conjugacy of a closed convex set. -/
private lemma support_subgradient_iff_indicator
    {n : ℕ} (C : Set (Fin n → ℝ)) (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (xStar x : Fin n → ℝ) :
    IsEuclideanSubgradientAt (SupportFunction.coordinate C) xStar x ↔
      IsEuclideanSubgradientAt (extendedIndicator C) x xStar := by
  let hSupport :=
    SupportFunction.coordinate_closedProperConvex_posHom C hCne hCconv
  have hConj :
      ERealConvex.fenchelConjugate (SupportFunction.coordinate C) = extendedIndicator C :=
    (ERealConvex.indicator_support_conjugate_pair C hCconv hCclosed).2
  -- The support function is closed, so conjugation inverts its subgradient relation.
  calc
    IsEuclideanSubgradientAt (SupportFunction.coordinate C) xStar x ↔
        IsEuclideanSubgradientAt (ERealConvex.fenchelConjugate (SupportFunction.coordinate C)) x xStar := by
          exact
            (euclidean_subgradient_fenchelConjugate_iff
              (n := n) (f := SupportFunction.coordinate C) hSupport.1 hSupport.2.1 xStar x).symm
    _ ↔ IsEuclideanSubgradientAt (extendedIndicator C) x xStar := by
          simp [hConj]

/-- For an indicator function, Theorem 23.5 identifies Euclidean
subgradients with primal Fenchel supremum attainment. -/
lemma indicatorSubgradient_iff_primalSupremumAttained
    {n : ℕ} (C : Set (Fin n → ℝ)) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt (extendedIndicator C) x xStar ↔
      PrimalFenchelSupremumAttainedAt (extendedIndicator C) x xStar := by
  have hIndicatorProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (extendedIndicator C) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty (C := C) hCconv hCne
  have hTFAE :=
    (euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
      (f := extendedIndicator C) hIndicatorProper x xStar).1
  -- The first two entries are the supporting inequality and primal attainment.
  simpa using hTFAE.out 0 1

/-- Primal attainment for the indicator function says exactly that
`x` lies in `C` and maximizes `z ↦ ⟪z, xStar⟫` over `C`. -/
lemma indicatorPrimalSupremumAttained_iff_mem_and_maximizes
    {n : ℕ} (C : Set (Fin n → ℝ)) (hCne : C.Nonempty) (x xStar : Fin n → ℝ) :
    PrimalFenchelSupremumAttainedAt (extendedIndicator C) x xStar ↔
      x ∈ C ∧ ∀ z ∈ C, dotProduct z xStar ≤ dotProduct x xStar := by
  constructor
  · intro hPrimal
    by_cases hxC : x ∈ C
    · refine ⟨hxC, ?_⟩
      intro z hzC
      -- On `C`, the indicator vanishes, so the attainment inequality becomes a real comparison.
      have hzE :
          (((dotProduct z xStar : ℝ) : EReal) ≤ ((dotProduct x xStar : ℝ) : EReal)) := by
        simpa [extendedIndicator, hxC, hzC] using hPrimal z
      exact EReal.coe_le_coe_iff.1 hzE
    · rcases hCne with ⟨c, hcC⟩
      -- If `x ∉ C`, evaluating the attainment inequality at a point of `C` forces a finite
      -- extended real to be `≤ ⊥`, which is impossible.
      have hc : (((dotProduct c xStar : ℝ) : EReal) ≤ (⊥ : EReal)) := by
        simpa [extendedIndicator, hcC, hxC] using hPrimal c
      exfalso
      exact EReal.coe_ne_bot _ ((le_bot_iff.mp hc))
  · rintro ⟨hxC, hMax⟩ z
    by_cases hzC : z ∈ C
    · -- For points of `C`, the primal inequality is exactly the maximality inequality.
      have hzE :
          (((dotProduct z xStar : ℝ) : EReal) ≤ ((dotProduct x xStar : ℝ) : EReal)) := by
        exact_mod_cast hMax z hzC
      simpa [extendedIndicator, hxC, hzC] using hzE
    · -- Off `C`, the indicator is `⊤`, so the left-hand side is `⊥`.
      simp [extendedIndicator, hxC, hzC]

/-- Subgradients of the coordinate support function are points attaining the support maximum. -/
theorem SupportFunction.coordinate_subgradient_iff_isMax
    {n : ℕ} (C : Set (Fin n → ℝ)) (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (xStar x : Fin n → ℝ) :
    IsEuclideanSubgradientAt (SupportFunction.coordinate C) xStar x ↔
      x ∈ C ∧ ∀ z ∈ C, dotProduct z xStar ≤ dotProduct x xStar := by
  -- Transport the support-function subgradient to the indicator function, then rewrite the
  -- indicator condition as primal attainment and finally as a maximum principle on `C`.
  calc
    IsEuclideanSubgradientAt (SupportFunction.coordinate C) xStar x ↔
        IsEuclideanSubgradientAt (extendedIndicator C) x xStar :=
      support_subgradient_iff_indicator
        C hCne hCclosed hCconv xStar x
    _ ↔ PrimalFenchelSupremumAttainedAt (extendedIndicator C) x xStar :=
      indicatorSubgradient_iff_primalSupremumAttained
        C hCne hCconv x xStar
    _ ↔ x ∈ C ∧ ∀ z ∈ C, dotProduct z xStar ≤ dotProduct x xStar :=
      indicatorPrimalSupremumAttained_iff_mem_and_maximizes
        C hCne x xStar
