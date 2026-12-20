/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalObjective
public import ReasLib.Analysis.Distribution.TotalVariation.Poincare
public import ReasLib.Analysis.Distribution.TotalVariation.BoundedSets
import ReasLib.Analysis.Distribution.TotalVariation.Algebra
import ReasLib.Analysis.Normed.Operator.BoundedLinearMap
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total-variation least-squares sublevels

An objective upper bound controls the total variation and the quadratic discrepancy.
The mean-value TV Poincaré inequality and a forward map that detects constants give
uniform norm bounds on sublevels with threshold below top.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The weighted total variation of the canonical `L¹` image of `f` is at most
any upper bound on its TV-regularized least-squares objective. -/
theorem weighted_tv_le_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    {B : EReal}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B) :
    (α : EReal) * totalVariation
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ B := by
  rw [tvRegularizedLeastSquaresPullback_apply] at hObj
  have hres_nonneg : (0 : EReal) ≤ ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) := by
    exact_mod_cast (show 0 ≤ ‖K f - g‖ ^ 2 / 2 by positivity)
  exact (le_add_of_nonneg_left hres_nonneg).trans hObj

/-- For a positive TV weight, half the squared `L²` residual at `f` is at most
any upper bound on its TV-regularized least-squares objective. -/
theorem residual_sq_half_le_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    {B : EReal}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B) :
    ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) ≤ B := by
  rw [tvRegularizedLeastSquaresPullback_apply] at hObj
  have hpenalty_nonneg : (0 : EReal) ≤
      (α : EReal) * totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) :=
    mul_nonneg (by exact_mod_cast le_of_lt hα) (totalVariation_nonneg _)
  exact (le_add_of_nonneg_right hpenalty_nonneg).trans hObj

/-- For a positive TV weight `α` and an objective upper bound `B < ⊤`, the total
variation of the canonical `L¹` image is bounded by the real part of `B / α`. -/
theorem tv_le_of_tvSublevel_lt_top
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (B : EReal)
    (hB : B < ⊤)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B) :
    totalVariation
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ (B / (α : EReal)).toReal := by
  -- First isolate the scaled TV term already controlled by the objective bound.
  have hscaled :
      (α : EReal) * totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ B :=
    weighted_tv_le_of_tvSublevel K g α hObj
  have hαE_pos : (0 : EReal) < (α : EReal) := by
    exact_mod_cast hα
  have hαE_ne_top : (α : EReal) ≠ ⊤ :=
    EReal.coe_ne_top α
  have hdiv_ne_top : B / (α : EReal) ≠ ⊤ := by
    -- The positive finite weight keeps the quotient below top, including when `B = ⊥`.
    rw [EReal.div_eq_inv_mul]
    refine (EReal.mul_ne_top ((α : EReal)⁻¹) B).2 ?_
    constructor
    · exact Or.inl <| ne_bot_of_gt <| EReal.inv_pos_of_pos_ne_top hαE_pos hαE_ne_top
    constructor
    · exact Or.inl <| EReal.inv_nonneg_of_nonneg <| le_of_lt hαE_pos
    constructor
    · exact Or.inl <| (EReal.inv_lt_top (α : EReal)).ne
    · exact Or.inr <| ne_of_lt hB
  have htv_div :
      totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ B / (α : EReal) := by
    -- Divide the scaled bound by the positive regularization parameter.
    exact (EReal.le_div_iff_mul_le hαE_pos hαE_ne_top).2 <| by
      simpa [mul_comm] using hscaled
  exact htv_div.trans <| EReal.le_coe_toReal hdiv_ne_top

/-- With positive TV weight and a threshold below top, the TV least-squares sublevel
is uniformly bounded in `Lᵖ` if the mean-value TV Poincaré inequality holds and
`K` is nonzero on the constant one. Poincaré controls the centered part, and the
residual and detection of constants control the scalar mean. -/
theorem exists_norm_le_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h_poincare : HasLpTVPoincare Ω p)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (B : EReal)
    (hB : B < ⊤) :
    ∃ M : ℝ, ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B →
      ‖f‖ ≤ M := by
  obtain ⟨CP, _, hP⟩ := h_poincare.centered_norm_le
  let one : MeasureTheory.Lp ℝ p (domainMeasure Ω) :=
    MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)
  let V : ℝ := (B / (α : EReal)).toReal
  let P : ℝ := CP * V
  let D : ℝ := |B.toReal| + 1
  let Q : ℝ := P + ((D + ‖g‖ + ‖K‖ * P) / ‖K one‖) * ‖one‖
  refine ⟨Q, ?_⟩
  intro f hf
  have htv : totalVariation
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ (V : EReal) :=
    tv_le_of_tvSublevel_lt_top K g α hα B hB hf
  have hcenter : ‖f - MeasureTheory.Lp.mean f • one‖ ≤ P := hP f V htv
  have hresE : ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) ≤ (B.toReal : EReal) :=
    (residual_sq_half_le_of_tvSublevel K g α hα hf).trans (EReal.le_coe_toReal hB.ne)
  have hresSq : ‖K f - g‖ ^ 2 / 2 ≤ B.toReal := by exact_mod_cast hresE
  have hres : ‖K f - g‖ ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg (‖K f - g‖ - 1), le_abs_self B.toReal]
  have hKf : ‖K f‖ ≤ D + ‖g‖ :=
    (norm_le_norm_sub_add (K f) g).trans (add_le_add hres le_rfl)
  apply (ContinuousLinearMap.norm_le_of_norm_sub_smul_le K one f
    (MeasureTheory.Lp.mean f) P hK_one hcenter).trans
  dsimp [Q]
  gcongr

/-- If the mean-value TV Poincaré inequality holds and `K` is nonzero on the
constant one, a sequence eventually in a TV least-squares sublevel of positive
weight and threshold below top has eventually bounded `L¹` norm. -/
theorem eventually_norm_l1_le_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h_poincare : HasLpTVPoincare Ω p)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (B : EReal)
    (hB : B < ⊤)
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (huB :
      ∀ᶠ n in Filter.atTop,
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤ B) :
    ∃ M : ℝ, ∀ᶠ n in Filter.atTop,
      ‖MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) (u n)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_tvSublevel h_poincare K g α hα hK_one B hB
  let L := MeasureTheory.Lp.inclusionBound (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  refine ⟨L * M, huB.mono ?_⟩
  intro n hn
  have hnorm := MeasureTheory.Lp.norm_inclusionLinear_le (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) (u n)
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hM (u n) hn) hL)

/-- An eventual L¹ norm bound and eventual membership in a TV least-squares
sublevel with threshold below top and positive weight make a tail BV-bounded. -/
lemma exists_isBVBounded_tail_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (B : EReal)
    (hB : B < ⊤)
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hL1 : ∃ M : ℝ, ∀ᶠ n in Filter.atTop, ‖(MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) (u n)‖ ≤ M)
    (huB :
      ∀ᶠ n in Filter.atTop,
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤ B) :
    ∃ N : ℕ,
      IsBVBounded
        {w : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) |
          ∃ n : ℕ, N ≤ n ∧ w = (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) (u n)} := by
  rcases hL1 with ⟨M, hM⟩
  rcases Filter.eventually_atTop.1 hM with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.1 huB with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  -- Unfold the BV-boundedness witness directly and combine the tail `L¹` and TV bounds.
  refine ⟨M + (B / (α : EReal)).toReal, ?_⟩
  intro w hw
  rcases hw with ⟨n, hn, rfl⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hnorm : ‖(MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out)) (u n)‖ ≤ M :=
    hN₁ n hn₁
  have htv :
      totalVariation ((MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) (u n)) ≤ (B / (α : EReal)).toReal :=
    tv_le_of_tvSublevel_lt_top
      (Ω := Ω) (p := p) K g α hα B hB (hN₂ n hn₂)
  -- Combine the tail `L¹` and total-variation bounds into the BV-boundedness inequality.
  calc
    ((‖(MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) (u n)‖ : ℝ) : EReal) + totalVariation ((MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out)) (u n))
        ≤ (M : EReal) + (((B / (α : EReal)).toReal : ℝ) : EReal) := by
          exact add_le_add (by exact_mod_cast hnorm) htv
    _ = ((M + (B / (α : EReal)).toReal : ℝ) : EReal) := by
          rw [EReal.coe_add]

end VariationalRegularization
