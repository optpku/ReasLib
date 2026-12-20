/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TVConvergence
public import ReasLib.Analysis.Distribution.TotalVariation.Approximation
import Mathlib.Tactic.Continuity

/-!
# Smooth-norm and Huber approximations of TV least squares

The penalty envelopes give volume-dependent bounds on the exact objective gaps.
These bounds yield strong Lᵖ convergence of constrained minimizing selections as
the positive smoothing parameters tend to zero.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- For positive weight α and parameter β, a smooth-norm least-squares minimizer
has exact TV objective at most the minimum plus α times β times the domain volume. -/
lemma smoothNormApprox_tvObjective_gap
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaBeta : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_beta_solution :
      ∀ β : ℝ, 0 < β →
        fAlphaBeta β ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (smoothNormApproxTotalVariation β))
            C (fAlphaBeta β))
    {β : ℝ}
    (hβ : 0 < β) :
    tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α (fAlphaBeta β) ≤
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha +
        (α : EReal) * ((((β * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) := by
  let toL1 := MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out)
  let J := smoothNormApproxTotalVariation (Ω := Ω) β
  let F := tvRegularizedLeastSquaresPullback toL1 K g α
  let G := regularizedLeastSquaresPullback toL1 K g α J
  let e := β * (domainMeasure Ω Set.univ).toReal
  obtain ⟨_, hfβmin⟩ := h_beta_solution β hβ
  -- Compare the two penalties at the perturbed and exact minimizers.
  have hlower := (smoothNormApproxTotalVariation_orderBounds (Ω := Ω)
    β hβ (toL1 (fAlphaBeta β))).1
  have hupper := (smoothNormApproxTotalVariation_orderBounds (Ω := Ω)
    β hβ (toL1 fAlpha)).2
  have hleft : F (fAlphaBeta β) ≤ G (fAlphaBeta β) := by
    simpa [F, G] using tvPullback_le_regularizedPullback_add_of_tv_le
      toL1 K g α hα.le J 0 (fAlphaBeta β) (by simpa [J] using hlower)
  have hmid : G (fAlphaBeta β) ≤ G fAlpha := hfβmin h_tv_solution.mem
  have hright : G fAlpha ≤ F fAlpha + (α : EReal) * (e : EReal) :=
    regularizedPullback_le_tvPullback_add_of_penalty_le toL1 K g α hα.le J e fAlpha hupper
  exact hleft.trans (hmid.trans hright)

/-- For positive weight α and parameter ε, a Huber least-squares minimizer has
exact TV objective at most the minimum plus α times ε/2 times the domain volume. -/
lemma huberApprox_tvObjective_gap
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaEpsilon : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_epsilon_solution :
      ∀ ε : ℝ, 0 < ε →
        fAlphaEpsilon ε ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (huberApproxTotalVariation ε))
            C (fAlphaEpsilon ε))
    {ε : ℝ}
    (hε : 0 < ε) :
    tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α (fAlphaEpsilon ε) ≤
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha +
        (α : EReal) * (((((ε / 2) * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) := by
  let toL1 := MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out)
  let J := huberApproxTotalVariation (Ω := Ω) ε
  let F := tvRegularizedLeastSquaresPullback toL1 K g α
  let G := regularizedLeastSquaresPullback toL1 K g α J
  let e := (ε / 2) * (domainMeasure Ω Set.univ).toReal
  obtain ⟨_, hfεmin⟩ := h_epsilon_solution ε hε
  -- Compare the two penalties at the perturbed and exact minimizers.
  have hlower := (huberApproxTotalVariation_orderBounds (Ω := Ω)
    ε hε (toL1 (fAlphaEpsilon ε))).1
  have hupper := (huberApproxTotalVariation_orderBounds (Ω := Ω) ε hε (toL1 fAlpha)).2
  have hTVle : totalVariation (Ω := Ω) (toL1 (fAlphaEpsilon ε)) ≤
      J (toL1 (fAlphaEpsilon ε)) + (e : EReal) :=
    (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot e))
      (Or.inl (EReal.coe_ne_top e))).1 hlower
  have hleft : F (fAlphaEpsilon ε) ≤ G (fAlphaEpsilon ε) + (α : EReal) * (e : EReal) :=
    tvPullback_le_regularizedPullback_add_of_tv_le toL1 K g α hα.le J e (fAlphaEpsilon ε) hTVle
  have hmid : G (fAlphaEpsilon ε) ≤ G fAlpha := hfεmin h_tv_solution.mem
  have hright : G fAlpha ≤ F fAlpha := by
    simpa [G, F] using regularizedPullback_le_tvPullback_add_of_penalty_le
      toL1 K g α hα.le J 0 fAlpha (by simpa [J] using hupper)
  exact hleft.trans (add_le_add (hmid.trans hright) le_rfl)

/-- Along a sequence of smooth-norm parameters tending to zero from above, the
selected minimizers are eventually feasible and their exact TV objective gap is
bounded by α times the parameters times the domain volume, which tends to zero. -/
lemma smoothNormApprox_seq_tvObjective_gap
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaBeta : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_beta_solution :
      ∀ β : ℝ, 0 < β →
        fAlphaBeta β ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (smoothNormApproxTotalVariation β))
            C (fAlphaBeta β))
    (βs : ℕ → ℝ)
    (hβs : Filter.Tendsto βs Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0))) :
    Filter.Tendsto
        (fun n ↦ α * (βs n * (domainMeasure Ω Set.univ).toReal))
        Filter.atTop
        (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        fAlphaBeta (βs n) ∈ C ∧
          tvRegularizedLeastSquaresPullback
            (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) K g α (fAlphaBeta (βs n)) ≤
            tvRegularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha +
              (((α * (βs n * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) := by
  -- Push the parameter sequence through the scalar error map.
  have hδ :
      Filter.Tendsto
        (fun n ↦ α * (βs n * (domainMeasure Ω Set.univ).toReal))
        Filter.atTop
        (nhds (0 : ℝ)) := by
    have hcont : Continuous fun β : ℝ ↦ α * (β * (domainMeasure Ω Set.univ).toReal) := by
      continuity
    simpa [Function.comp_def] using (hcont.tendsto 0).comp (hβs.mono_right nhdsWithin_le_nhds)
  have hβs_pos : ∀ᶠ n in Filter.atTop, βs n ∈ Set.Ioi (0 : ℝ) :=
    eventually_mem_of_tendsto_nhdsWithin hβs
  refine ⟨by simpa using hδ, ?_⟩
  filter_upwards [hβs_pos] with n hn
  have hgap := smoothNormApprox_tvObjective_gap
    C K g α hα fAlpha fAlphaBeta h_tv_solution h_beta_solution hn
  exact ⟨(h_beta_solution (βs n) hn).1, by simpa using hgap⟩

/-- Along a sequence of Huber parameters tending to zero from above, the
selected minimizers are eventually feasible and their exact TV objective gap is
bounded by α times half the parameters times the domain volume, which tends to zero. -/
lemma huberApprox_seq_tvObjective_gap
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaEpsilon : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_epsilon_solution :
      ∀ ε : ℝ, 0 < ε →
        fAlphaEpsilon ε ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (huberApproxTotalVariation ε))
            C (fAlphaEpsilon ε))
    (εs : ℕ → ℝ)
    (hεs : Filter.Tendsto εs Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0))) :
    Filter.Tendsto
        (fun n ↦ α * ((εs n / 2) * (domainMeasure Ω Set.univ).toReal))
        Filter.atTop
        (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        fAlphaEpsilon (εs n) ∈ C ∧
          tvRegularizedLeastSquaresPullback
            (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) K g α (fAlphaEpsilon (εs n)) ≤
            tvRegularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha +
              (((α * ((εs n / 2) * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) := by
  -- Push the parameter sequence through the scalar error map.
  have hδ :
      Filter.Tendsto
        (fun n ↦ α * ((εs n / 2) * (domainMeasure Ω Set.univ).toReal))
        Filter.atTop
        (nhds (0 : ℝ)) := by
    have hcont : Continuous fun ε : ℝ ↦ α * ((ε / 2) * (domainMeasure Ω Set.univ).toReal) := by
      continuity
    simpa [Function.comp_def] using (hcont.tendsto 0).comp (hεs.mono_right nhdsWithin_le_nhds)
  have hεs_pos : ∀ᶠ n in Filter.atTop, εs n ∈ Set.Ioi (0 : ℝ) :=
    eventually_mem_of_tendsto_nhdsWithin hεs
  refine ⟨by simpa using hδ, ?_⟩
  filter_upwards [hεs_pos] with n hn
  have hgap := huberApprox_tvObjective_gap
    C K g α hα fAlpha fAlphaEpsilon h_tv_solution h_epsilon_solution hn
  exact ⟨(h_epsilon_solution (εs n) hn).1, by simpa using hgap⟩

/-- For positive TV weight and a closed constraint, any selection of smooth-norm
least-squares minimizers at positive parameters converges in Lᵖ norm to the unique
exact TV minimizer as β tends to zero from above. The domain is bounded with
bounded BV extension, p is strictly subcritical, the mean-value TV Poincaré
inequality holds, and the forward map is nonzero on the constant one. -/
theorem tendsto_smoothNormApprox_tvMinimizers
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ) (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (h_poincare : HasLpTVPoincare Ω p)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaBeta : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (h_beta_solution :
      ∀ β : ℝ, 0 < β →
        fAlphaBeta β ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (smoothNormApproxTotalVariation β))
            C (fAlphaBeta β)) :
    Filter.Tendsto fAlphaBeta (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds fAlpha) := by
  let δ : ℝ → ℝ := fun β ↦ α * (β * (domainMeasure Ω Set.univ).toReal)
  have hcont : Continuous δ := by
    dsimp [δ]
    continuity
  have hδ : Filter.Tendsto δ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa [δ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_tvMinimizer_of_eventually_gap hd hΩ hp_lt C hC_closed K g α hα
    hK_one h_poincare fAlpha h_tv_unique fAlphaBeta δ hδ
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have hgap := smoothNormApprox_tvObjective_gap
    C K g α hα fAlpha fAlphaBeta h_tv_solution h_beta_solution hpos
  exact ⟨(h_beta_solution t hpos).1, by simpa [δ] using hgap⟩

/-- For positive TV weight and a closed constraint, any selection of Huber
least-squares minimizers at positive parameters converges in Lᵖ norm to the unique
exact TV minimizer as ε tends to zero from above. The domain is bounded with
bounded BV extension, p is strictly subcritical, the mean-value TV Poincaré
inequality holds, and the forward map is nonzero on the constant one. -/
theorem tendsto_huberApprox_tvMinimizers
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ) (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (h_poincare : HasLpTVPoincare Ω p)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaEpsilon : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (h_epsilon_solution :
      ∀ ε : ℝ, 0 < ε →
        fAlphaEpsilon ε ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (huberApproxTotalVariation ε))
            C (fAlphaEpsilon ε)) :
    Filter.Tendsto fAlphaEpsilon (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds fAlpha) := by
  let δ : ℝ → ℝ := fun ε ↦ α * ((ε / 2) * (domainMeasure Ω Set.univ).toReal)
  have hcont : Continuous δ := by
    dsimp [δ]
    continuity
  have hδ : Filter.Tendsto δ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa [δ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_tvMinimizer_of_eventually_gap hd hΩ hp_lt C hC_closed K g α hα
    hK_one h_poincare fAlpha h_tv_unique fAlphaEpsilon δ hδ
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have hgap := huberApprox_tvObjective_gap
    C K g α hα fAlpha fAlphaEpsilon h_tv_solution h_epsilon_solution hpos
  exact ⟨(h_epsilon_solution t hpos).1, by simpa [δ] using hgap⟩

end VariationalRegularization
