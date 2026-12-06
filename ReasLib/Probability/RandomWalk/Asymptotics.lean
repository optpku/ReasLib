/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Probability.Distributions.Rademacher

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Probability.RandomWalk.FairSigns
import ReasLib.Probability.RandomWalk.Martingale
import ReasLib.Probability.RandomWalk.PartialSum

/-!
# Asymptotics of symmetric simple random walks

An integer walk with independent symmetric Rademacher increments almost
surely has extended-real limsup `+∞` and liminf `-∞`. Thus almost every path
fails to converge in the extended reals.

The real-valued positions also fail to be uniformly integrable in `L¹`.
Uniform integrability would pass to the walk centered at its initial
position and give martingale convergence, contradicting the oscillation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 11.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory.SimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- Integer negation preserves the symmetric Rademacher measure. -/
private lemma map_neg_rademacherMeasure :
    Measure.map (fun z : ℤ ↦ -z) rademacherMeasure = rademacherMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  classical
  simp only [rademacherMeasure_apply, Set.mem_preimage, neg_neg]
  exact add_comm _ _

/-- Centering a uniformly integrable real-cast walk by its initial position `X 0`
preserves uniform integrability at exponent one. -/
private lemma uniformIntegrable_centered
    (hUI : UniformIntegrable (fun n ω ↦ (X n ω : ℝ)) 1 P) :
    UniformIntegrable (fun n ω ↦ ((X n ω - X 0 ω : ℤ) : ℝ)) 1 P := by
  let C : ℕ → Ω → ℝ := fun _ ω ↦ (X 0 ω : ℝ)
  have hconst : UniformIntegrable C 1 P := by
    refine uniformIntegrable_const le_rfl ?_ ?_
    · simp
    · simpa [C] using hUI.memLp 0
  -- Proof comment: subtract the time-constant family `C` from the original uniformly integrable
  -- walk.
  have hsub : UniformIntegrable ((fun n ω ↦ (X n ω : ℝ)) - C) 1 P := by
    refine ⟨fun n ↦ (hUI.aestronglyMeasurable n).sub (hconst.aestronglyMeasurable n), ?_, ?_⟩
    · exact hUI.unifIntegrable.sub hconst.unifIntegrable le_rfl
        hUI.aestronglyMeasurable hconst.aestronglyMeasurable
    · obtain ⟨walkBound, hWalkBound⟩ := hUI.2.2
      obtain ⟨offsetBound, hOffsetBound⟩ := hconst.2.2
      refine ⟨walkBound + offsetBound, fun n ↦ ?_⟩
      simpa [sub_eq_add_neg] using
        (eLpNorm_add_le (hUI.aestronglyMeasurable n)
          (hconst.aestronglyMeasurable n).neg le_rfl).trans (by
            rw [eLpNorm_neg]
            exact add_le_add (hWalkBound n) (hOffsetBound n))
  have hcentered : (fun n ω ↦ ((X n ω - X 0 ω : ℤ) : ℝ)) = (fun n ω ↦ (X n ω : ℝ)) - C := by
    funext n ω
    exact Int.cast_sub (X n ω) (X 0 ω)
  rw [hcentered]
  exact hsub

/-- For an integer walk with independent symmetric Rademacher increments, the extended-real
limsup of its positions is almost surely `+∞`. -/
theorem ae_limsup_eq_top
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤ := by
  -- Local instance justification (proof-local temporary data): The first increment law supplies the probability instance required by the fair-sign threshold theorem.
  letI : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  let Δ : ℕ → Ω → ℤ := fun n ω ↦ X (n + 1) ω - X n ω
  let Δm : ℕ → Ω → ℤ := fun n ↦ (hX_law n).aemeasurable.mk (Δ n)
  have hΔm_eq : ∀ n, Δ n =ᵐ[P] Δm n := by
    intro n
    simpa [Δ, Δm] using (hX_law n).aemeasurable.ae_eq_mk
  have hΔm_meas : ∀ n, Measurable (Δm n) := by
    intro n
    simpa [Δm] using (hX_law n).aemeasurable.measurable_mk
  have hΔm_indep : iIndepFun Δm P := hX_indep.congr hΔm_eq
  have hΔm_law : ∀ n, HasLaw (Δm n) rademacherMeasure P := by
    intro n
    exact (hX_law n).congr (hΔm_eq n).symm
  have hΔm_neg :
      ∀ n : ℕ, P (Set.preimage (Δm n) (Set.singleton (-1 : ℤ))) = (2 : ℝ≥0∞)⁻¹ := by
    intro n
    calc
      P (Δm n ⁻¹' {(-1 : ℤ)}) = rademacherMeasure {(-1 : ℤ)} :=
        (hΔm_law n).measure_eq (p := fun z ↦ z ∈ ({(-1 : ℤ)} : Set ℤ))
          (measurableSet_singleton _)
      _ = (2 : ℝ≥0∞)⁻¹ := by norm_num [rademacherMeasure_apply, one_div]
  have hΔm_pos :
      ∀ n : ℕ, P (Set.preimage (Δm n) (Set.singleton (1 : ℤ))) = (2 : ℝ≥0∞)⁻¹ := by
    intro n
    calc
      P (Δm n ⁻¹' {(1 : ℤ)}) = rademacherMeasure {(1 : ℤ)} :=
        (hΔm_law n).measure_eq (p := fun z ↦ z ∈ ({(1 : ℤ)} : Set ℤ))
          (measurableSet_singleton _)
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [rademacherMeasure_apply_singleton_one, one_div]
  have h_all : ∀ᵐ ω ∂P, ∀ n, Δ n ω = Δm n ω := by
    simpa [Filter.EventuallyEq] using (ae_all_iff.2 hΔm_eq)
  filter_upwards
    [ae_infinite_partial_sum_ge_of_independent_fair_signs
      (μ := P) (X := Δm) hΔm_meas hΔm_indep hΔm_neg hΔm_pos,
      h_all] with ω hω hωeq
  -- Proof comment: translate infinitely many threshold crossings of the increment partial sums
  -- back to infinitely many crossings of the walk itself.
  rw [EReal.eq_top_iff_forall_lt]
  intro N
  let M : ℤ := Int.ceil N + 1
  have hM_freq :
      ∃ᶠ n in atTop, (((M : ℤ) : ℝ) : EReal) ≤ (((X n ω : ℤ) : ℝ) : EReal) := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine (hω (M - X 0 ω)).mono ?_
    intro n hn
    have hsum : randomWalkProcess Δm n ω = X n ω - X 0 ω := by
      rw [randomWalkProcess_apply]
      calc
        ∑ j ∈ Finset.range n, Δm j ω = ∑ j ∈ Finset.range n, Δ j ω :=
          Finset.sum_congr rfl fun j _ ↦ (hωeq j).symm
        _ = X n ω - X 0 ω := Finset.sum_range_sub (fun j ↦ X j ω) n
    change M - X 0 ω ≤ randomWalkProcess Δm n ω at hn
    rw [hsum] at hn
    have hInt : M ≤ X n ω := by omega
    exact_mod_cast hInt
  have hM_le :
      ((((M : ℤ) : ℝ) : EReal)) ≤ limsup (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop :=
    (le_limsup_iff').2 fun z hz ↦ hM_freq.mono fun n hn ↦ le_trans hz.le hn
  have hNM : (N : EReal) < ((((M : ℤ) : ℝ) : EReal)) := by
    have hNM_real : N < (M : ℝ) := by
      calc
        N ≤ (Int.ceil N : ℝ) := by exact_mod_cast Int.le_ceil N
        _ < (Int.ceil N : ℝ) + 1 := by linarith
        _ = (M : ℝ) := by
          dsimp [M]
          norm_num
    exact_mod_cast hNM_real
  exact hNM.trans_le hM_le

/-- For an integer walk with independent symmetric Rademacher increments, the extended-real
liminf of its positions is almost surely `-∞`. -/
theorem ae_liminf_eq_bot
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P) :
    ∀ᵐ ω ∂P, liminf (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊥ := by
  have hNeg : HasLaw (fun z : ℤ ↦ -z) rademacherMeasure rademacherMeasure :=
    ⟨measurable_neg.aemeasurable, map_neg_rademacherMeasure⟩
  have hNegLaw (n : ℕ) :
      HasLaw (fun ω ↦ -X (n + 1) ω - -X n ω) rademacherMeasure P := by
    simpa only [sub_eq_add_neg, neg_add, neg_neg] using hNeg.fun_comp (hX_law n)
  have hNegIndep : iIndepFun (fun n ω ↦ -X (n + 1) ω - -X n ω) P := by
    simpa only [Function.comp_def, sub_eq_add_neg, neg_add, neg_neg] using
      hX_indep.comp (fun _ z ↦ (-z : ℤ)) (fun _ ↦ measurable_neg)
  filter_upwards [ae_limsup_eq_top (X := fun n ω ↦ -X n ω) hNegLaw hNegIndep] with ω hω
  have hNegLiminf : -liminf (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤ := by
    rw [← EReal.limsup_neg]
    change limsup (fun n ↦ -(((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤
    simpa only [Int.cast_neg, EReal.coe_neg] using hω
  simpa using congrArg Neg.neg hNegLiminf

/-- An integer walk with independent symmetric Rademacher increments almost surely has both
extended-real limsup `+∞` and extended-real liminf `-∞`. -/
theorem ae_limsup_eq_top_and_liminf_eq_bot
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤ ∧
      liminf (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊥ := by
  -- Proof comment: intersect the two full-measure oscillation events.
  filter_upwards
    [ae_limsup_eq_top hX_law hX_indep,
      ae_liminf_eq_bot hX_law hX_indep]
    with ω hsup hinf
  exact ⟨hsup, hinf⟩

/-- An integer walk with independent symmetric Rademacher increments cannot converge almost
surely in the extended reals, even to a path-dependent improper limit. -/
theorem not_ae_improperly_convergent
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P) :
    ¬ ∀ᵐ ω ∂P, ∃ ℓ : EReal,
        Tendsto (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop (𝓝 ℓ) := by
  -- Local instance justification (proof-local temporary data): The first increment law supplies the probability instance for the almost-sure event's mass.
  letI : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  intro hconv
  have hcontra : ∀ᵐ ω ∂P, False := by
    filter_upwards
      [ae_limsup_eq_top_and_liminf_eq_bot
        hX_law hX_indep, hconv] with ω hω hωconv
    rcases hωconv with ⟨ℓ, hℓ⟩
    have hsup : limsup (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ℓ := Filter.Tendsto.limsup_eq hℓ
    have hinf : liminf (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ℓ := Filter.Tendsto.liminf_eq hℓ
    have htop : (⊤ : EReal) = ℓ := by simpa [hω.1] using hsup
    have hbot : (⊥ : EReal) = ℓ := by simpa [hω.2] using hinf
    exact top_ne_bot (htop.trans hbot.symm)
  have hprob : P {ω | False} = 1 := (ae_iff_prob_eq_one (by simp)).1 hcontra
  simp at hprob

/-- The real-cast positions of an integer walk with independent symmetric Rademacher increments
are not uniformly integrable at exponent one. -/
theorem not_uniformIntegrable
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P) :
    ¬ UniformIntegrable (fun n ω ↦ (X n ω : ℝ)) 1 P := by
  -- Local instance justification (proof-local temporary data): The first increment law makes the measure finite, as required by submartingale convergence.
  letI : IsFiniteMeasure P := (hX_law 0).isFiniteMeasure
  intro hUI
  let Δ : ℕ → Ω → ℤ := fun n ω ↦ X (n + 1) ω - X n ω
  let Δm : ℕ → Ω → ℤ := fun n ↦ (hX_law n).aemeasurable.mk (Δ n)
  let W : ℕ → Ω → ℤ := randomWalkProcess Δm
  let Wℝ : ℕ → Ω → ℝ := fun n ω ↦ (W n ω : ℝ)
  let hW_strMeas : ∀ n, StronglyMeasurable (Wℝ n) := fun n ↦
    Int.cast_continuous.comp_stronglyMeasurable
      ((measurable_random_walk_partial_sum Δm
        (fun k ↦ (hX_law k).aemeasurable.measurable_mk) n).stronglyMeasurable)
  let ℱW : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural Wℝ hW_strMeas
  have hΔm_eq : ∀ n, Δ n =ᵐ[P] Δm n := by
    intro n
    simpa [Δ, Δm] using (hX_law n).aemeasurable.ae_eq_mk
  have hΔm_indep : iIndepFun Δm P := hX_indep.congr hΔm_eq
  have hΔm_law : ∀ n, HasLaw (Δm n) rademacherMeasure P := by
    intro n
    exact (hX_law n).congr (hΔm_eq n).symm
  have hW_eq_centered_all : ∀ᵐ ω ∂P, ∀ n, W n ω = X n ω - X 0 ω := by
    have h_all : ∀ᵐ ω ∂P, ∀ n, Δ n ω = Δm n ω := by
      simpa [Filter.EventuallyEq] using (ae_all_iff.2 hΔm_eq)
    filter_upwards [h_all] with ω hω n
    calc
      W n ω = randomWalkProcess Δm n ω := by
        rfl
      _ = randomWalkProcess Δ n ω := by
        rw [randomWalkProcess_apply, randomWalkProcess_apply]
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact (hω j).symm
      _ = X n ω - X 0 ω := by
        rw [randomWalkProcess_apply]
        exact Finset.sum_range_sub (fun j ↦ X j ω) n
  have hW_eq_centered : ∀ n, W n =ᵐ[P] fun ω ↦ X n ω - X 0 ω := by
    intro n
    filter_upwards [hW_eq_centered_all] with ω hω
    exact hω n
  have hW_UI : UniformIntegrable Wℝ 1 P := by
    have hcentered_UI :
        UniformIntegrable (fun n ω ↦ ((X n ω - X 0 ω : ℤ) : ℝ)) 1 P :=
      uniformIntegrable_centered (P := P) (X := X) hUI
    have hWℝ_eq_centered :
        ∀ n, Wℝ n =ᵐ[P] fun ω ↦ ((X n ω - X 0 ω : ℤ) : ℝ) := by
      intro n
      filter_upwards [hW_eq_centered n] with ω hω
      simpa [Wℝ] using congrArg (fun z : ℤ ↦ (z : ℝ)) hω
    exact (uniformIntegrable_congr_ae hWℝ_eq_centered).2 hcentered_UI
  have hW_zero : W 0 = 0 := randomWalkProcess_zero Δm
  have hW_meas : ∀ n, Measurable (W n) := by
    intro n
    exact measurable_random_walk_partial_sum Δm
      (fun k ↦ (hX_law k).aemeasurable.measurable_mk) n
  have hW_indep : iIndepFun (fun n ω ↦ W (n + 1) ω - W n ω) P := by
    refine hΔm_indep.congr ?_
    intro n
    filter_upwards with ω
    simpa [W] using (randomWalkProcess_increment Δm n ω).symm
  have hW_law : ∀ n, HasLaw (fun ω ↦ W (n + 1) ω - W n ω) rademacherMeasure P := by
    intro n
    refine (hΔm_law n).congr ?_
    filter_upwards with ω
    simpa [W] using randomWalkProcess_increment Δm n ω
  have hW_mart : Martingale Wℝ ℱW P := by
    simpa [Wℝ, ℱW, hW_strMeas] using
      (squareIntegrable_martingale hW_zero hW_meas hW_indep hW_law).2
  have hW_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Wℝ n ω) atTop (𝓝 (ℱW.limitProcess Wℝ P ω)) := by
    -- Proof comment: the measurable centered walk is a uniformly integrable martingale, so the
    -- mathlib convergence theorem gives almost-sure convergence to its canonical limit process.
    simpa [ℱW] using
      hW_mart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hW_UI
  have hX_tendsto :
      ∀ᵐ ω ∂P, ∃ ℓ : EReal, Tendsto (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop (𝓝 ℓ) := by
    filter_upwards [hW_tendsto, hW_eq_centered_all] with ω hω hωeq
    refine ⟨(((ℱW.limitProcess Wℝ P ω + (X 0 ω : ℝ)) : ℝ) : EReal), ?_⟩
    have hreal :
        Tendsto (fun n ↦ Wℝ n ω + (X 0 ω : ℝ)) atTop
          (𝓝 (ℱW.limitProcess Wℝ P ω + (X 0 ω : ℝ))) := by
      simpa using hω.add tendsto_const_nhds
    have hpoint : ∀ n, (X n ω : ℝ) = Wℝ n ω + (X 0 ω : ℝ) := by
      intro n
      have hEq : (W n ω : ℝ) = (X n ω : ℝ) - (X 0 ω : ℝ) := by
        exact_mod_cast hωeq n
      linarith
    have hXreal :
        Tendsto (fun n ↦ (X n ω : ℝ)) atTop
          (𝓝 (ℱW.limitProcess Wℝ P ω + (X 0 ω : ℝ))) := by
      -- Proof comment: adding back the time-constant offset recovers the original walk.
      refine Tendsto.congr' ?_ hreal
      filter_upwards with n
      simp [hpoint n]
    simpa using (EReal.tendsto_coe).2 hXreal
  exact
    not_ae_improperly_convergent
      hX_law hX_indep hX_tendsto

end ProbabilityTheory.SimpleRandomWalk
