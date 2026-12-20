/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import ReasLib.Probability.MonteCarlo
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli

/-!
# Limit behavior of Bernoulli sequences

Independent Bernoulli variables with success probabilities `1 / (n + 1)`
converge in probability to zero, while successes occur infinitely often
almost surely. For an infinite product law with a fixed Bernoulli
parameter, the empirical mean converges to that parameter almost surely.
The sets of sequences with the respective limits show that product laws
with distinct parameters are mutually singular.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 6 and 7.
-/

public section

open Filter MeasureTheory unitInterval
open scoped BigOperators ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The harmonic Bernoulli success parameter at zero-based index `n` is `1 / (n + 1)`. -/
@[expose] noncomputable def harmonicBernoulliParameter (n : ℕ) : I :=
  ⟨(1 : ℝ) / (n + 1), div_mem zero_le_one (by positivity) <| by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)⟩

/-- The singleton preimages of an independent sequence of measurable real functions
form an independent sequence of events. -/
private lemma iIndepSet_preimage_singleton_of_iIndepFun
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hYm : ∀ n, Measurable (Y n)) (c : ℝ)
    (hY : iIndepFun Y P) :
    iIndepSet (fun n ↦ {ω | Y n ω = c}) P := by
  refine (iIndepSet_iff_meas_biInter (μ := P) (f := fun n ↦ {ω | Y n ω = c})
    (fun n ↦ (hYm n) (measurableSet_singleton c))).2 ?_
  intro s
  simpa only [Set.preimage, Set.mem_singleton_iff] using
    hY.measure_inter_preimage_eq_mul s (sets := fun _ ↦ ({c} : Set ℝ))
      (fun _ _ ↦ measurableSet_singleton c)

/-- A real sequence bounded above by `1` and frequently equal to `1` has limsup `1`. -/
private lemma limsup_eq_one_of_frequently_eq_one_of_forall_le_one {x : ℕ → ℝ}
    (hx_le : ∀ n, x n ≤ 1) (hfreq : ∃ᶠ n in atTop, x n = 1) :
    limsup x atTop = 1 := by
  have hfreq_le : ∃ᶠ n in atTop, 1 ≤ x n := by
    exact hfreq.mono fun _ hn => by simp [hn]
  have hCobdd : IsCoboundedUnder (· ≤ ·) atTop x := by
    exact IsCoboundedUnder.of_frequently_ge hfreq_le
  have hBdd : IsBoundedUnder (· ≤ ·) atTop x := by
    exact isBoundedUnder_of_eventually_le (Eventually.of_forall hx_le)
  -- Frequent equality to `1` gives the lower bound, while `x n ≤ 1` gives the
  -- upper bound on every tail.
  exact le_antisymm
    (Filter.limsup_le_of_le hCobdd (Eventually.of_forall hx_le))
    (Filter.le_limsup_of_frequently_le hfreq_le hBdd)

/-- A jointly independent real sequence with one-trial binomial marginals of success probability
`1 / (n + 1)` converges in probability to zero and has pointwise limsup one almost surely.
In particular, convergence in measure need not imply almost-sure convergence to the same limit. -/
theorem harmonicBernoulli_tendstoInMeasure_zero_and_ae_limsup_eq_one
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (h_indep : iIndepFun X P)
    (h_law : ∀ n, HasLaw (X n) (Bin(ℝ, 1, harmonicBernoulliParameter n)) P) :
    TendstoInMeasure P X atTop (fun _ ↦ (0 : ℝ)) ∧
      ∀ᵐ ω ∂P, limsup (fun n ↦ X n ω) atTop = 1 := by
  let Y : ℕ → Ω → ℝ := fun n ↦ (h_law n).aemeasurable.mk (X n)
  have hY_meas : ∀ n, Measurable (Y n) := by
    intro n
    exact (h_law n).aemeasurable.measurable_mk
  have hY_ae : ∀ n, Y n =ᵐ[P] X n := by
    intro n
    exact (h_law n).aemeasurable.ae_eq_mk.symm
  have hY_indep : iIndepFun Y P := by
    -- Independence is stable under coordinatewise a.e. replacement.
    exact h_indep.congr fun n ↦ (hY_ae n).symm
  have hY_law : ∀ n, HasLaw (Y n) (Bin(ℝ, 1, harmonicBernoulliParameter n)) P := by
    intro n
    exact (h_law n).congr (hY_ae n)
  have hY_support : ∀ n, ∀ᵐ ω ∂P, Y n ω = 0 ∨ Y n ω = 1 := by
    intro n
    exact HasLaw.ae_eq_zero_or_one_of_binomial_one P (hY_law n)
  have hSuccess (n : ℕ) :
      P {ω | Y n ω = 1} = ENNReal.ofReal ((1 : ℝ) / (n + 1)) := by
    exact HasLaw.measure_eq_one_of_binomial_one P (hY_law n)
  have hY_tendsto : TendstoInMeasure P Y atTop (fun _ ↦ (0 : ℝ)) := by
    -- The deviation event is either the success event `{Y n = 1}` or the empty
    -- set, depending on whether `ε ≤ 1`.
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
    simp only [sub_zero]
    intro ε hε
    by_cases hε1 : ε ≤ 1
    · have hProb :
          (fun n : ℕ ↦ P.real {ω | ε ≤ ‖Y n ω‖}) = fun n : ℕ ↦ (1 : ℝ) / (n + 1) := by
        funext n
        have hEvent :
            {ω | ε ≤ ‖Y n ω‖} =ᵐ[P] {ω | Y n ω = 1} := by
          filter_upwards [hY_support n] with ω hω
          change (ε ≤ ‖Y n ω‖) = (Y n ω = 1)
          rcases hω with h0 | h1
          · simp [h0, not_le.mpr hε]
          · simp [h1, hε1]
        rw [measureReal_def, measure_congr hEvent, hSuccess n]
        exact ENNReal.toReal_ofReal (by positivity)
      rw [hProb]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
    · have hε_gt : 1 < ε := lt_of_not_ge hε1
      have hProb :
          (fun n : ℕ ↦ P.real {ω | ε ≤ ‖Y n ω‖}) = fun _ : ℕ ↦ 0 := by
        funext n
        have hEvent : {ω | ε ≤ ‖Y n ω‖} =ᵐ[P] (∅ : Set Ω) := by
          filter_upwards [hY_support n] with ω hω
          change (ε ≤ ‖Y n ω‖) = (ω ∈ (∅ : Set Ω))
          rcases hω with h0 | h1
          · simp [h0, not_le.mpr hε]
          · simp [h1, not_le.mpr hε_gt]
        rw [measureReal_def, measure_congr hEvent]
        simp
      rw [hProb]
      exact tendsto_const_nhds
  let s : ℕ → Set Ω := fun n ↦ {ω | Y n ω = 1}
  have hs_meas : ∀ n, MeasurableSet (s n) := by
    intro n
    exact (hY_meas n) (measurableSet_singleton 1)
  have hs_indep : iIndepSet s P := by
    -- Singleton preimages inherit independence from the measurable family `Y`.
    simpa [s] using iIndepSet_preimage_singleton_of_iIndepFun (hYm := hY_meas) (c := 1) hY_indep
  have hs_series : (∑' n : ℕ, P (s n)) = ⊤ := by
    have hPartial :
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, P (s k)) atTop (𝓝 (⊤ : ENNReal)) := by
      have hReal :
          Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1)) atTop atTop :=
        Real.tendsto_sum_range_one_div_nat_succ_atTop
      have hOfReal :
          Tendsto
            (fun N : ℕ ↦ ENNReal.ofReal (∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1)))
            atTop (𝓝 (⊤ : ENNReal)) :=
        ENNReal.tendsto_ofReal_nhds_top.2 hReal
      refine hOfReal.congr' <| Eventually.of_forall fun N ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simpa [s] using (hSuccess k).symm
      · intro k hk
        positivity
    have htsum : (⊤ : ENNReal) = ∑' n : ℕ, P (s n) :=
      tendsto_nhds_unique hPartial (ENNReal.tendsto_nat_tsum fun n ↦ P (s n))
    simpa using htsum.symm
  have hs_limsup_ae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    -- The divergent harmonic series and independence trigger Borel-Cantelli.
    exact
      (MeasureTheory.mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs_meas)).2
        (ProbabilityTheory.measure_limsup_eq_one (μ := P) (s := s) hs_meas hs_indep hs_series)
  have hY_support_all : ∀ᵐ ω ∂P, ∀ n, Y n ω = 0 ∨ Y n ω = 1 := by
    rw [ae_all_iff]
    intro n
    exact hY_support n
  have hY_limsup_ae : ∀ᵐ ω ∂P, limsup (fun n ↦ Y n ω) atTop = 1 := by
    -- On the full-measure `{0,1}` support, frequent successes give limsup `1`.
    filter_upwards [hs_limsup_ae, hY_support_all] with ω hω_limsup hω_support
    have hfreqY : ∃ᶠ n in atTop, Y n ω = 1 := by
      simpa [s, Filter.mem_limsup_iff_frequently_mem] using hω_limsup
    have hY_le : ∀ n, Y n ω ≤ 1 := by
      intro n
      rcases hω_support n with h0 | h1
      · simp [h0]
      · simp [h1]
    exact limsup_eq_one_of_frequently_eq_one_of_forall_le_one hY_le hfreqY
  have hY_eq_all : ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω := by
    rw [ae_all_iff]
    intro n
    exact hY_ae n
  refine ⟨TendstoInMeasure.congr hY_ae EventuallyEq.rfl hY_tendsto, ?_⟩
  filter_upwards [hY_limsup_ae, hY_eq_all] with ω hω_limsup hω_eq
  have hSeq : (fun n ↦ Y n ω) = fun n ↦ X n ω := funext hω_eq
  simpa [hSeq] using hω_limsup

open MeasureTheory.Measure

-- Proof sketch: apply the strong law of large numbers to the coordinate projections under each
-- Bernoulli product measure; the empirical means converge almost surely to the parameter, so the
-- full-measure convergence sets are disjoint when `p ≠ q`.
/-- Under the Bernoulli product law with parameter `r`, the empirical
mean of the coordinate indicators converges almost surely to `r`. -/
private lemma bernoulliProduct_ae_tendsto_empiricalMean (r : NNReal) (hr : r ≤ 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩)),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, _root_.cond (ω i) (1 : ℝ) 0) / n) atTop
        (𝓝 (r : ℝ)) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩))
  let score : Bool → ℝ := fun b ↦ _root_.cond b 1 0
  have hscore_meas : Measurable score := Measurable.of_discrete
  have hcoord_law (n : ℕ) : HasLaw (Function.eval n) (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩)) n).hasLaw
  have hcoord_indep : iIndepFun Function.eval μ := by
    simpa [μ] using
      (iIndepFun_infinitePi (fun _ ↦ measurable_id) :
        iIndepFun Function.eval
          (Measure.infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩))))
  have hscore_integrable : Integrable score (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hscore_meas.aestronglyMeasurable ?_
    filter_upwards with b
    cases b <;> norm_num [score]
  have hscore_expectation : (∫ b, score b ∂(bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩)) = (r : ℝ) := by
    simpa [score] using
      (integral_bernoulliMeasure true false
        ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩ score)
  have hlimit := tendsto_sample_average_of_hasLaw_ae μ (bernoulliMeasure true false ⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hr⟩)
    Function.eval (fun _ _ hij ↦ hcoord_indep.indepFun hij) hcoord_law hscore_integrable
  rw [hscore_expectation] at hlimit
  simpa [μ, score] using hlimit

/-- The infinite Bernoulli product measures on Boolean sequences with distinct parameters
in `[0, 1]` are mutually singular. -/
theorem bernoulliProduct_mutuallySingular_of_ne (p q : NNReal) (hp : p ≤ 1) (hq : q ≤ 1)
    (hpq : p ≠ q) :
    infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, by exact_mod_cast hp⟩)) ⟂ₘ
      infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(q : ℝ), q.coe_nonneg, by exact_mod_cast hq⟩)) := by
  let μp : Measure (ℕ → Bool) := infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, by exact_mod_cast hp⟩))
  let μq : Measure (ℕ → Bool) := infinitePi (fun _ : ℕ ↦ (bernoulliMeasure true false ⟨(q : ℝ), q.coe_nonneg, by exact_mod_cast hq⟩))
  let A_p : Set (ℕ → Bool) := {ω |
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, _root_.cond (ω i) (1 : ℝ) 0) / n) atTop (𝓝 (p : ℝ))}
  let A_q : Set (ℕ → Bool) := {ω |
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, _root_.cond (ω i) (1 : ℝ) 0) / n) atTop (𝓝 (q : ℝ))}
  have hAp_ae : ∀ᵐ ω ∂μp, ω ∈ A_p := by
    simpa [μp, A_p] using bernoulliProduct_ae_tendsto_empiricalMean p hp
  have hAq_ae : ∀ᵐ ω ∂μq, ω ∈ A_q := by
    simpa [μq, A_q] using bernoulliProduct_ae_tendsto_empiricalMean q hq
  have hAp_compl : μp A_pᶜ = 0 := by
    exact ae_iff.mp hAp_ae
  have hAq_compl : μq A_qᶜ = 0 := by
    exact ae_iff.mp hAq_ae
  have hpq_real : (p : ℝ) ≠ (q : ℝ) := fun h_eq ↦ hpq (NNReal.coe_injective h_eq)
  have hdisj : A_p ∩ A_q = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
    rcases hω with ⟨hpω, hqω⟩
    exact hpq_real (tendsto_nhds_unique hpω hqω)
  -- Use the two full-measure convergence sets as the singularity partition.
  refine MutuallySingular.mk hAp_compl hAq_compl ?_
  intro ω _
  by_cases hp_mem : ω ∈ A_p
  · by_cases hq_mem : ω ∈ A_q
    · exfalso
      have hnot_mem : ω ∉ A_p ∩ A_q := by simp [hdisj]
      exact hnot_mem ⟨hp_mem, hq_mem⟩
    · exact Or.inr hq_mem
  · exact Or.inl hp_mem

end ProbabilityTheory
