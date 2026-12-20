/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Poisson tails, sums, and vector laws

A uniform upper bound on the rates gives summable Poisson tails at thresholds
growing with the index, so the corresponding exceedances occur only finitely
often almost surely. Finite sums of independent Poisson counts have rate equal
to the sum of the individual rates.

The Poisson vector law is the product of its coordinate laws and determines the
rate vector. The scalar laws also admit an absolute continuity criterion that
accounts for the point mass at zero when the rate vanishes.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2, 5, and 7.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

open Filter MeasureTheory
open MeasureTheory.Measure
open scoped BigOperators

namespace ProbabilityTheory

/-- The factorial envelope for Poisson rates bounded by `Λ`, restricted to masses at
indices `m ≥ n + 1`. -/
private noncomputable abbrev poissonTailEnvelope (Λ : NNReal) (n m : ℕ) : ENNReal :=
  if n + 1 ≤ m then ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial) else 0

/-- For a Poisson rate `r ≤ Λ`, the mass at `m` is at most `Λ^m / m!`. -/
lemma poisson_mass_le_pow_div_factorial (Λ r : NNReal) (hr : r ≤ Λ) (m : ℕ) :
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / m.factorial ≤ (Λ : ℝ) ^ m / m.factorial := by
  have hpow : (r : ℝ) ^ m ≤ (Λ : ℝ) ^ m := by
    exact_mod_cast pow_le_pow_left' hr m
  have hexp : Real.exp (-(r : ℝ)) ≤ 1 := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (neg_nonpos.mpr (show (0 : ℝ) ≤ r by positivity))
  have hmul : Real.exp (-(r : ℝ)) * (r : ℝ) ^ m ≤ (Λ : ℝ) ^ m := by
    calc
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ m ≤ (r : ℝ) ^ m := by
        exact mul_le_of_le_one_left (by positivity) hexp
      _ ≤ (Λ : ℝ) ^ m := hpow
  -- The exponential factor is at most `1`, so only the power term matters.
  exact div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (m.factorial : ℝ))

/-- The factorial series weighted by its natural index is summable. -/
private lemma summable_nat_mul_pow_div_factorial (Λ : NNReal) :
    Summable (fun m : ℕ ↦ (m : ℝ) * (Λ : ℝ) ^ m / m.factorial) := by
  have hpow : Summable (fun m : ℕ ↦ (Λ : ℝ) ^ m / m.factorial) :=
    Real.summable_pow_div_factorial (Λ : ℝ)
  have hbase : Summable (fun m : ℕ ↦ (Λ : ℝ) * ((Λ : ℝ) ^ m / m.factorial)) :=
    hpow.mul_left (Λ : ℝ)
  have hterm : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * (Λ : ℝ) ^ (m + 1) / (m + 1).factorial
        = (Λ : ℝ) * ((Λ : ℝ) ^ m / m.factorial) := by
    intro m
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hm' : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    -- Cancel the common factor `(m + 1)` after rewriting `(m + 1)!`.
    field_simp [hm', hf]
  have hshift :
      Summable
        (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (Λ : ℝ) ^ (m + 1) / (m + 1).factorial) :=
    hbase.congr (fun m => (hterm m).symm)
  -- Shift back from the `m + 1` series to the original index.
  exact
    (summable_nat_add_iff
      (f := fun m : ℕ ↦ (m : ℝ) * (Λ : ℝ) ^ m / m.factorial) 1).1 hshift

/-- For fixed `m`, exactly `m` shifted indices satisfy `n + 1 ≤ m`. -/
private lemma tsum_ite_succ_le_const (m : ℕ) (c : ENNReal) :
    (∑' n : ℕ, if n + 1 ≤ m then c else 0) = (m : ENNReal) * c := by
  calc
    (∑' n : ℕ, if n + 1 ≤ m then c else 0)
        = Finset.sum (Finset.range m) (fun n ↦ if n + 1 ≤ m then c else 0) := by
            refine tsum_eq_sum (α := ENNReal) (L := SummationFilter.unconditional ℕ)
              (f := fun n : ℕ ↦ if n + 1 ≤ m then c else 0) (s := Finset.range m) ?_
            intro n hn
            simp only [Finset.mem_range] at hn
            simp [hn]
    _ = Finset.sum (Finset.range m) (fun _ ↦ c) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            simp only [Finset.mem_range] at hn
            simp [hn]
    _ = (m : ENNReal) * c := by
            simp [Finset.card_range]

/-- For Poisson rates uniformly bounded by `Λ`, the upper-tail probabilities at
thresholds `n + 1` under the corresponding rates `rates (n + 1)` have finite sum. -/
lemma tsum_poissonMeasure_Ici_succ_ne_top (Λ : NNReal) (rates : ℕ → NNReal)
    (hΛ : ∀ n, rates n ≤ Λ) :
    (∑' n : ℕ, (poissonMeasure (rates (n + 1))) (Set.Ici (n + 1))) ≠ ⊤ := by
  have htail_le : ∀ n : ℕ,
      (poissonMeasure (rates (n + 1))) (Set.Ici (n + 1))
        ≤ ∑' m : ℕ, poissonTailEnvelope Λ n m := by
    intro n
    rw [← (poissonMeasure (rates (n + 1))).tsum_indicator_apply_singleton
      (Set.Ici (n + 1)) measurableSet_Ici]
    -- Compare each Poisson tail term with the uniform envelope termwise.
    refine ENNReal.tsum_le_tsum ?_
    intro m
    by_cases hnm : n + 1 ≤ m
    · have hm : m ∈ Set.Ici (n + 1) := hnm
      rw [Set.indicator_of_mem hm, poissonMeasure_singleton, poissonTailEnvelope, ite_eq_left hnm]
      exact ENNReal.ofReal_le_ofReal (poisson_mass_le_pow_div_factorial Λ _ (hΛ (n + 1)) m)
    · have hnotmem : m ∉ Set.Ici (n + 1) := hnm
      simp [poissonTailEnvelope, Set.indicator_of_notMem, hnotmem, hnm]
  have hseries_le :
      (∑' n : ℕ, (poissonMeasure (rates (n + 1))) (Set.Ici (n + 1)))
        ≤ ∑' n : ℕ, ∑' m : ℕ, poissonTailEnvelope Λ n m := by
    exact ENNReal.tsum_le_tsum htail_le
  have hcount : ∀ m : ℕ,
      (∑' n : ℕ, poissonTailEnvelope Λ n m)
        = (m : ENNReal) * ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial) := by
    intro m
    simpa [poissonTailEnvelope] using
      tsum_ite_succ_le_const m (ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial))
  have hnum :
      (∑' m : ℕ, (m : ENNReal) * ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial)) ≠ ⊤ := by
    have hsum := summable_nat_mul_pow_div_factorial Λ
    have hnonneg : ∀ m : ℕ, 0 ≤ (m : ℝ) * (Λ : ℝ) ^ m / m.factorial := by
      intro m
      positivity
    have hterm : ∀ m : ℕ,
        (m : ENNReal) * ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial)
          = ENNReal.ofReal ((m : ℝ) * (Λ : ℝ) ^ m / m.factorial) := by
      intro m
      have hm : 0 ≤ (m : ℝ) := by positivity
      calc
        (m : ENNReal) * ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial)
            = ENNReal.ofReal (m : ℝ) * ENNReal.ofReal ((Λ : ℝ) ^ m / m.factorial) := by
                simp [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((m : ℝ) * ((Λ : ℝ) ^ m / m.factorial)) := by
                symm
                exact ENNReal.ofReal_mul hm
        _ = ENNReal.ofReal ((m : ℝ) * (Λ : ℝ) ^ m / m.factorial) := by
                ring_nf
    -- Convert the ENNReal series to the corresponding real series.
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_ne_top
  have hbound_ne_top :
      (∑' n : ℕ, ∑' m : ℕ, poissonTailEnvelope Λ n m) ≠ ⊤ := by
    rw [ENNReal.tsum_comm]
    simpa [hcount] using hnum
  -- The dominated double series is finite, so the original shifted tail series is finite as well.
  exact ne_top_of_le_ne_top hbound_ne_top hseries_le

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `X n` has Poisson law with rate `rates n` for every `n` and the rates are uniformly
bounded by `Λ`, the event that `X n ≥ n` for infinitely many `n` has probability zero. -/
theorem measure_limsup_poisson_ge_index_eq_zero [IsProbabilityMeasure μ]
    (Λ : NNReal) (rates : ℕ → NNReal)
    (hΛ : ∀ n, rates n ≤ Λ) (X : ℕ → Ω → ℕ)
    (hX : ∀ n, HasLaw (X n) (poissonMeasure (rates n)) μ) :
    μ (limsup (fun n ↦ X n ⁻¹' Set.Ici n) atTop) = 0 := by
  -- Shift away the finite `n = 0` prefix so the textbook counting starts at `1`.
  rw [← limsup_nat_add (fun n ↦ X n ⁻¹' Set.Ici n) 1]
  apply MeasureTheory.measure_limsup_atTop_eq_zero
  have hseries :
      (∑' n : ℕ, μ (X (n + 1) ⁻¹' Set.Ici (n + 1))) ≠ ⊤ := by
    calc
      (∑' n : ℕ, μ (X (n + 1) ⁻¹' Set.Ici (n + 1)))
          = ∑' n : ℕ, (poissonMeasure (rates (n + 1))) (Set.Ici (n + 1)) := by
              congr with n
              exact (hX (n + 1)).measure_eq (p := (n + 1 ≤ ·)) measurableSet_Ici
      _ ≠ ⊤ := tsum_poissonMeasure_Ici_succ_ne_top Λ rates hΛ
  -- The first Borel-Cantelli lemma now gives measure zero for the limsup event.
  exact hseries

open scoped ProbabilityTheory NNReal

universe v

/-- The finite product law of scalar Poisson measures with rate vector `rate`. -/
@[expose] noncomputable def poissonVector {ι : Type v} [Fintype ι] (rate : ι → ℝ≥0) :
    MeasureTheory.Measure (ι → ℝ) :=
  MeasureTheory.Measure.pi (fun i ↦ Po(ℝ, rate i))

/-- `poissonVector rate` is the finite product of the coordinate Poisson laws. -/
theorem poissonVector_eq_pi {ι : Type v} [Fintype ι] (rate : ι → ℝ≥0) :
    poissonVector rate = MeasureTheory.Measure.pi (fun i ↦ Po(ℝ, rate i)) :=
  rfl

/-- The singleton mass of `poissonVector rate` factors into the coordinatewise Poisson masses. -/
theorem poissonVector_apply_singleton {ι : Type v} [Fintype ι]
    (rate : ι → ℝ≥0) (x : ι → ℝ) :
    poissonVector rate {x} = ∏ i, Po(ℝ, rate i) {x i} := by
  rw [poissonVector_eq_pi rate]
  exact MeasureTheory.Measure.pi_singleton (μ := fun i ↦ Po(ℝ, rate i)) x

/-- The rate vector of a finite Poisson product law is determined by the law itself. -/
theorem poissonVector_eq_iff {ι : Type v} [Fintype ι]
    {rate₁ rate₂ : ι → ℝ≥0} :
    poissonVector rate₁ = poissonVector rate₂ ↔ rate₁ = rate₂ := by
  constructor
  · intro h
    funext i
    have hcoord :
        Po(ℝ, rate₁ i) = Po(ℝ, rate₂ i) := by
      have hmap := congrArg (MeasureTheory.Measure.map (Function.eval i)) h
      rw [poissonVector_eq_pi, poissonVector_eq_pi,
        (MeasureTheory.measurePreserving_eval (fun j ↦ Po(ℝ, rate₁ j)) i).map_eq,
        (MeasureTheory.measurePreserving_eval (fun j ↦ Po(ℝ, rate₂ j)) i).map_eq] at hmap
      exact hmap
    have hnat : Po(rate₁ i) = Po(rate₂ i) :=
      (MeasurableEmbedding.natCast (α := ℝ)).map_injective hcoord
    have hzero : Po(rate₁ i) {0} = Po(rate₂ i) {0} :=
      congrArg (fun ν : MeasureTheory.Measure ℕ ↦ ν {0}) hnat
    have hexp : Real.exp (-(rate₁ i : ℝ)) = Real.exp (-(rate₂ i : ℝ)) := by
      have hzeroReal := congrArg ENNReal.toReal hzero
      rw [poissonMeasure_singleton, poissonMeasure_singleton] at hzeroReal
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hzeroReal
      simpa using hzeroReal
    have hcoe : (rate₁ i : ℝ) = (rate₂ i : ℝ) := by
      exact neg_injective (Real.exp_injective hexp)
    exact NNReal.coe_injective hcoe
  · rintro rfl
    rfl

/-- A joint law given by `poissonVector rate` is the finite product of scalar Poisson laws
with rates `rate i`. -/
private lemma jointLawPiForm
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {rate : ι → ℝ≥0}
    (h_joint : HasLaw (fun ω i ↦ X i ω) (poissonVector rate) μ) :
    HasLaw (fun ω i ↦ X i ω) (MeasureTheory.Measure.pi fun i ↦ Po(ℝ, rate i)) μ := by
  -- Normalize the target law into the product form expected by the independence API.
  simpa [poissonVector_eq_pi rate] using h_joint

/-- The coordinates of a random vector with joint Poisson product law have scalar Poisson
laws with the corresponding rates. -/
private lemma coordinateHasLaw_of_jointPoissonLaw
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {rate : ι → ℝ≥0}
    (h_joint_pi :
      HasLaw (fun ω i ↦ X i ω) (MeasureTheory.Measure.pi fun i ↦ Po(ℝ, rate i)) μ) :
    ∀ i, HasLaw (X i) Po(ℝ, rate i) μ := by
  intro i
  -- Project the joint law to the `i`-th coordinate by the measure-preserving evaluation map.
  have h_eval :
      MeasureTheory.MeasurePreserving
        (Function.eval i)
        (MeasureTheory.Measure.pi fun j ↦ Po(ℝ, rate j))
        Po(ℝ, rate i) :=
    MeasureTheory.measurePreserving_eval (fun j ↦ Po(ℝ, rate j)) i
  have h_eval_law : HasLaw ((Function.eval i) ∘ fun ω j ↦ X j ω) Po(ℝ, rate i) μ :=
    h_eval.hasLaw.comp h_joint_pi
  -- The composed evaluation map is definitionally the `i`-th scalar coordinate.
  change HasLaw (X i) Po(ℝ, rate i) μ at h_eval_law
  exact h_eval_law

/-- Independent coordinates with scalar Poisson laws have joint law equal to the finite
product of those scalar laws. -/
private lemma jointPoissonLaw_of_iIndep_and_coordinates
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {rate : ι → ℝ≥0}
    (h_indep : iIndepFun X μ)
    (h_poisson : ∀ i, HasLaw (X i) Po(ℝ, rate i) μ) :
    HasLaw (fun ω i ↦ X i ω) (MeasureTheory.Measure.pi fun i ↦ Po(ℝ, rate i)) μ := by
  -- Use the standard product-law characterization of independent coordinates.
  exact (iIndepFun_iff_hasLaw_pi_pi h_poisson).1 h_indep

/-- A finite real random vector on a probability space has joint law `poissonVector rate`
if and only if its coordinates are independent and each coordinate `X i` has scalar
Poisson law with rate `rate i`. -/
theorem hasLaw_poissonVector_iff
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {rate : ι → ℝ≥0} :
    HasLaw (fun ω i ↦ X i ω) (poissonVector rate) μ ↔
      iIndepFun X μ ∧ ∀ i, HasLaw (X i) Po(ℝ, rate i) μ := by
  constructor
  · intro h_joint
    -- First move the bundled law into explicit product form.
    have h_joint_pi := jointLawPiForm h_joint
    -- Then read off the scalar Poisson law on each coordinate.
    have h_poisson := coordinateHasLaw_of_jointPoissonLaw h_joint_pi
    -- The product-law characterization now returns independence.
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi h_poisson).2 h_joint_pi, h_poisson⟩
  · rintro ⟨h_indep, h_poisson⟩
    -- Reassemble the joint product law from independent Poisson coordinates.
    have h_joint_pi := jointPoissonLaw_of_iIndep_and_coordinates h_indep h_poisson
    simpa [poissonVector_eq_pi rate] using h_joint_pi

/-- The Poisson measure with rate zero is the Dirac mass at zero. -/
lemma poissonMeasureZeroEqDirac :
    (poissonMeasure (0 : NNReal) : Measure ℕ) = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [poissonMeasure_singleton]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [Ne.symm hn, zero_pow hn]

/-- Under a probability measure, the constant zero random variable has Poisson law with rate
zero. -/
lemma hasLawZeroPoissonMeasureZero {μ : Measure Ω} [IsProbabilityMeasure μ] :
    HasLaw (fun _ : Ω ↦ (0 : ℕ)) (poissonMeasure 0) μ := by
  rw [poissonMeasureZeroEqDirac]
  exact hasLaw_dirac_of_ae_eq (Filter.EventuallyEq.rfl)

/-- A finite sum of independent Poisson variables is Poisson with the
sum of the rates. -/
theorem iIndepFun.hasLaw_sum_range_poissonMeasure
    {P : Measure Ω} [IsProbabilityMeasure P]
    {rates : ℕ → NNReal} {Y : ℕ → Ω → ℕ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (poissonMeasure (rates n)) P) :
    ∀ N : ℕ,
      HasLaw (∑ n ∈ Finset.range N, Y n)
        (poissonMeasure (∑ n ∈ Finset.range N, rates n)) P
  | 0 => by
      -- The empty sum is identically zero, whose law is `poissonMeasure 0`.
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
      exact hasLawZeroPoissonMeasureZero
  | N + 1 => by
      have hsum :
          HasLaw (∑ n ∈ Finset.range N, Y n)
            (poissonMeasure (∑ n ∈ Finset.range N, rates n)) P :=
        iIndepFun.hasLaw_sum_range_poissonMeasure hY_indep hY_law N
      have hindep :
          IndepFun (∑ n ∈ Finset.range N, Y n) (Y N) P :=
        hY_indep.indepFun_sum_range_succ₀ (fun n ↦ (hY_law n).aemeasurable) N
      have hstep :
          HasLaw ((∑ n ∈ Finset.range N, Y n) + Y N)
            (poissonMeasure ((∑ n ∈ Finset.range N, rates n) + rates N))
            P :=
        hindep.hasLaw_add_poissonMeasure hsum (hY_law N)
      -- Rewrite the successor-range sum on both the random-variable side and the
      -- rate side.
      simpa [Finset.sum_range_succ] using hstep

/-- A positive-rate Poisson law has no nonempty null sets. -/
private lemma poissonMeasure_nullSet_eq_empty_of_pos (β : NNReal) (hβ : 0 < β) {s : Set ℕ}
    (hs : poissonMeasure β s = 0) :
    s = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun n hn ↦ ?_
  -- Every singleton has strictly positive mass when the Poisson rate is positive.
  have hsingle_zero : poissonMeasure β ({n} : Set ℕ) = 0 := by
    exact measure_mono_null (Set.singleton_subset_iff.mpr hn) hs
  have hsingle_pos : 0 < poissonMeasure β ({n} : Set ℕ) := by
    exact (ENNReal.toReal_pos_iff.mp (ProbabilityTheory.poissonMeasure_real_singleton_pos n hβ)).1
  exact (ne_of_gt hsingle_pos hsingle_zero).elim

/-- `Poi_α` is absolutely continuous with respect to `Poi_β` exactly when the reference rate
`β` is positive or the source rate `α` is zero. -/
theorem poissonMeasure_absolutelyContinuous_iff (α β : NNReal) :
    poissonMeasure α ≪ poissonMeasure β ↔ 0 < β ∨ α = 0 := by
  constructor
  · intro h
    by_cases hβ : 0 < β
    · exact Or.inl hβ
    · have hβ_zero : β = 0 := le_antisymm (le_of_not_gt hβ) bot_le
      right
      by_contra hα_zero
      have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα_zero
      -- When `β = 0`, the singleton `{1}` is `Poi_β`-null but not `Poi_α`-null unless `α = 0`.
      have hβ_singleton_zero : poissonMeasure β ({1} : Set ℕ) = 0 := by
        rw [hβ_zero, poissonMeasure_singleton]
        simp
      have hα_singleton_zero : poissonMeasure α ({1} : Set ℕ) = 0 := h hβ_singleton_zero
      have hα_singleton_pos : 0 < poissonMeasure α ({1} : Set ℕ) := by
        exact (ENNReal.toReal_pos_iff.mp
          (ProbabilityTheory.poissonMeasure_real_singleton_pos 1 hα_pos)).1
      exact (ne_of_gt hα_singleton_pos hα_singleton_zero).elim
  · rintro (hβ | hα_zero)
    · refine AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      -- Positive-rate Poisson laws have only the empty set as a null set.
      have hs_empty := poissonMeasure_nullSet_eq_empty_of_pos β hβ hs
      simpa [hs_empty]
    · subst hα_zero
      by_cases hβ : 0 < β
      · refine AbsolutelyContinuous.mk fun s _ hs ↦ ?_
        -- Positive-rate Poisson laws have only the empty set as a null set.
        have hs_empty := poissonMeasure_nullSet_eq_empty_of_pos β hβ hs
        simpa [hs_empty]
      · have hβ_zero : β = 0 := le_antisymm (le_of_not_gt hβ) bot_le
        subst hβ_zero
        -- Equal measures are absolutely continuous.
        exact AbsolutelyContinuous.rfl

end ProbabilityTheory
