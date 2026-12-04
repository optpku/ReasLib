/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Binomial
public import ReasLib.Probability.Distributions.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Poisson splitting and conditional binomial laws

A Poisson number of independent categorical draws gives independent
Poisson cell counts. A cell of probability `q` has Poisson parameter
`α * q` when the total has parameter `α` and is independent of the
draws. Conversely, for two independent Poisson counts, the first count
conditioned on a total of `n` has a binomial law with `n` trials and
success probability equal to its share of the total rate, whenever the
conditioning event has positive probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 5 and 8.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace ProbabilityTheory

variable {α : NNReal}

/-- The real-valued Poisson/multinomial mass factors into the product of
the corresponding Poisson singleton masses on each cell. -/
private lemma poisson_multinomial_real_mass_eq_prod {ι : Type*} [Fintype ι]
    (q : ι → NNReal) (hq : (∑ i, q i) = 1) (k : ι → ℕ) :
    (poissonMeasure α).real {∑ i, k i} * Nat.multinomial Finset.univ k * ∏ i, ((q i : ℝ) ^ k i) =
      ∏ i, (poissonMeasure (α * q i)).real {k i} := by
  -- Proof comment: unfold the multinomial coefficient and then separate the exponential, power,
  -- and factorial contributions across the finite product.
  classical
  rw [Nat.multinomial]
  simp_rw [poissonMeasure_real_singleton, div_eq_mul_inv]
  have hq' : (∑ i, (q i : ℝ)) = 1 := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) hq
  have hprod_ne : (↑(∏ i, (k i).factorial) : ℝ) ≠ 0 := by
    positivity
  have hfact_ne : (↑((∑ i, k i).factorial) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (∑ i, k i)
  have hdiv :
      (↑((∑ i, k i).factorial / ∏ i, (k i).factorial) : ℝ) =
        (↑((∑ i, k i).factorial) : ℝ) / ↑(∏ i, (k i).factorial) := by
    rw [Nat.cast_div (Nat.prod_factorial_dvd_factorial_sum Finset.univ k) hprod_ne]
  rw [hdiv]
  simp_rw [div_eq_mul_inv, mul_assoc]
  have hexp :
      ∏ x, Real.exp (-↑(α * q x)) = Real.exp (-↑α) := by
    rw [← Real.exp_sum]
    have hsum : (∑ x, -↑(α * q x)) = -(↑α * ∑ x, (q x : ℝ)) := by
      simp_rw [NNReal.coe_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hsum, hq']
    simp
  have hpow :
      ∏ x, (↑(α * q x) : ℝ) ^ k x = ((↑α : ℝ) ^ (∑ x, k x)) * ∏ x, (q x : ℝ) ^ k x := by
    simp_rw [NNReal.coe_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hinv :
      ∏ x, (↑(k x).factorial : ℝ)⁻¹ = (↑(∏ x, (k x).factorial) : ℝ)⁻¹ := by
    convert
      (Finset.prod_inv_distrib (s := Finset.univ) (f := fun x ↦ ((↑(k x).factorial : ℝ)))) using 1
    simp
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hexp, hpow, hinv]
  field_simp [hprod_ne, hfact_ne]

/-- The multinomial-times-Poisson singleton mass is exactly the singleton
mass of the product Poisson law on the finite alphabet, with each rate scaled by the
corresponding PMF weight. -/
theorem poissonMultinomialMass_eq_prodPoissonMass {ι : Type*} [Fintype ι]
    (α : NNReal) (p : PMF ι) (k : ι → ℕ) :
    (poissonMeasure α) {∑ i, k i} * ((Nat.multinomial Finset.univ k : ENNReal) * ∏ i, p i ^ k i) =
      ∏ i, (poissonMeasure (α * (p i).toNNReal)) {k i} := by
  let q : ι → NNReal := fun i ↦ (p i).toNNReal
  have hpcoe : ∀ i, p i = (q i : ENNReal) := by
    intro i
    exact (ENNReal.coe_toNNReal (p.apply_ne_top i)).symm
  have hqsum : (∑ i, q i) = 1 := by
    apply ENNReal.coe_inj.mp
    simpa [hpcoe, tsum_fintype] using p.tsum_coe
  have hpow :
      ∏ i, p i ^ k i = ENNReal.ofReal (∏ i, ((q i : ℝ) ^ k i)) := by
    -- Proof comment: each PMF weight is finite, so we can rewrite it through `toNNReal`.
    calc
      ∏ i, p i ^ k i = ∏ i, ((q i : ENNReal) ^ k i) := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        rw [hpcoe]
      _ = ∏ i, ENNReal.ofReal ((q i : ℝ) ^ k i) := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        simp
      _ = ENNReal.ofReal (∏ i, ((q i : ℝ) ^ k i)) := by
        symm
        exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (fun i hi ↦ by positivity)
  have hleft :
      (poissonMeasure α) {∑ i, k i} * ((Nat.multinomial Finset.univ k : ENNReal) * ∏ i, p i ^ k i) =
        ENNReal.ofReal
          ((poissonMeasure α).real {∑ i, k i} * Nat.multinomial Finset.univ k *
            ∏ i, ((q i : ℝ) ^ k i)) := by
    -- Proof comment: rewrite the Poisson singleton mass and the PMF weights into a single
    -- nonnegative real product.
    rw [hpow, ← ENNReal.ofReal_natCast]
    conv_lhs => rw [poissonMeasure_singleton, ← poissonMeasure_real_singleton]
    calc
      ENNReal.ofReal ((poissonMeasure α).real {∑ i, k i}) *
          (ENNReal.ofReal ↑(Nat.multinomial Finset.univ k) *
            ENNReal.ofReal (∏ i, (q i : ℝ) ^ k i)) =
        ENNReal.ofReal ((poissonMeasure α).real {∑ i, k i}) *
          ENNReal.ofReal (↑(Nat.multinomial Finset.univ k) * ∏ i, (q i : ℝ) ^ k i) := by
            rw [← ENNReal.ofReal_mul]
            positivity
      _ =
        ENNReal.ofReal
          ((poissonMeasure α).real {∑ i, k i} *
            (↑(Nat.multinomial Finset.univ k) * ∏ i, (q i : ℝ) ^ k i)) := by
            have hmult_nonneg :
                0 ≤ (↑(Nat.multinomial Finset.univ k) : ℝ) * ∏ i, (q i : ℝ) ^ k i := by
              positivity
            exact (ENNReal.ofReal_mul measureReal_nonneg).symm
      _ =
        ENNReal.ofReal
          ((poissonMeasure α).real {∑ i, k i} * ↑(Nat.multinomial Finset.univ k) *
            ∏ i, (q i : ℝ) ^ k i) := by
            ring_nf
  have hright :
      ∏ i, (poissonMeasure (α * (p i).toNNReal)) {k i} =
        ENNReal.ofReal (∏ i, (poissonMeasure (α * q i)).real {k i}) := by
    -- Proof comment: the product Poisson singleton mass is the product of the coordinate
    -- Poisson weights, hence one `ofReal` of the finite real product.
    rw [show (∏ i, (poissonMeasure (α * (p i).toNNReal)) {k i}) =
        ∏ i, ENNReal.ofReal ((poissonMeasure (α * q i)).real {k i}) by
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [poissonMeasure_singleton, poissonMeasure_real_singleton]]
    symm
    refine ENNReal.ofReal_prod_of_nonneg ?_
    intro i hi
    exact measureReal_nonneg
  rw [hleft, hright, poisson_multinomial_real_mass_eq_prod (α := α) q hqsum k]

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- Count the occurrences of each value among the first `L ω` terms of the zero-indexed
sequence `Y` at `ω`. -/
@[expose] def poissonizedMultinomialCount (L : Ω → ℕ) (Y : ℕ → Ω → Fin m)
    (ω : Ω) : Fin m → ℕ :=
  multinomialCount (fun j : Fin (L ω) ↦ Y j) ω

omit [MeasurableSpace Ω] in
private theorem poissonizedMultinomialCount_preimage_singleton
    (L : Ω → ℕ) (Y : ℕ → Ω → Fin m) (k : Fin m → ℕ) :
    poissonizedMultinomialCount L Y ⁻¹' {k} =
      L ⁻¹' {∑ i, k i} ∩
        multinomialCount (fun j : Fin (∑ i, k i) ↦ Y j) ⁻¹' {k} := by
  have hprefix (ω : Ω) (h : L ω = ∑ i, k i) :
      poissonizedMultinomialCount L Y ω =
        multinomialCount (fun j : Fin (∑ i, k i) ↦ Y j) ω := by
    exact congrArg (fun n ↦ multinomialCount (fun j : Fin n ↦ Y j) ω) h
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
  constructor
  · intro hk
    have h : L ω = ∑ i, k i := by
      rw [← hk]
      exact (sum_multinomialCount (fun j : Fin (L ω) ↦ Y j) ω).symm
    exact ⟨h, (hprefix ω h).symm.trans hk⟩
  · rintro ⟨h, hk⟩
    exact (hprefix ω h).trans hk

/-- The singleton probability for a histogram of independent samples with common law `p`
and an independent Poisson sample size is the Poisson mass of the total count times the
fixed-length multinomial mass. -/
theorem measure_poissonizedMultinomialCount_eq
    (L : Ω → ℕ) (Y : ℕ → Ω → Fin m) (p : PMF (Fin m))
    (hL : HasLaw L (poissonMeasure α) P)
    (hLY : IndepFun L (fun ω n ↦ Y n ω) P)
    (hY : iIndepFun Y P) (h_law : ∀ n, HasLaw (Y n) p.toMeasure P)
    (k : Fin m → ℕ) :
    P (poissonizedMultinomialCount L Y ⁻¹' {k}) =
      poissonMeasure α {∑ i, k i} *
        ((Nat.multinomial Finset.univ k : ENNReal) * ∏ i, p i ^ k i) := by
  let n := ∑ i, k i
  let prefixTuple : (ℕ → Fin m) → Fin n → Fin m := fun y j ↦ y j
  let count : (Fin n → Fin m) → Fin m → ℕ := Fin.wordHistogram
  have hprefix : Measurable prefixTuple :=
    measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : ℕ)
  have hindep : IndepFun L (multinomialCount (fun j : Fin n ↦ Y j)) P := by
    change IndepFun (id ∘ L) ((count ∘ prefixTuple) ∘ fun ω n ↦ Y n ω) P
    exact hLY.comp measurable_id ((measurable_of_finite count).comp hprefix)
  rw [poissonizedMultinomialCount_preimage_singleton,
    hindep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    ← Measure.map_apply_of_aemeasurable hL.aemeasurable (measurableSet_singleton _), hL.map_eq]
  have hmass :=
    @multinomialCount_preimage_singleton_eq_multinomial_of_sum_eq Ω m n _ P
      hL.isProbabilityMeasure p (fun j : Fin n ↦ Y j) (hY.precomp Fin.val_injective)
      (fun j ↦ h_law j) k rfl
  rw [hmass]

/-- The histogram of independent samples with common law `p` and an independent
Poisson sample size of rate `α` has the product law of Poisson counts with rates
`α * (p i).toNNReal`. -/
theorem hasLaw_poissonizedMultinomialCount_pi_poisson
    (L : Ω → ℕ) (Y : ℕ → Ω → Fin m) (p : PMF (Fin m))
    (hL : HasLaw L (poissonMeasure α) P)
    (hLY : IndepFun L (fun ω n ↦ Y n ω) P)
    (hY : iIndepFun Y P) (h_law : ∀ n, HasLaw (Y n) p.toMeasure P) :
    HasLaw (poissonizedMultinomialCount L Y)
      (Measure.pi (fun i ↦ poissonMeasure (α * (p i).toNNReal))) P := by
  have hnull : NullMeasurable (poissonizedMultinomialCount L Y) P := by
    refine measurable_to_countable' ?_
    intro k
    change NullMeasurableSet (poissonizedMultinomialCount L Y ⁻¹' {k}) P
    rw [poissonizedMultinomialCount_preimage_singleton]
    refine (hL.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton _)).inter ?_
    let n := ∑ i, k i
    have htuple : AEMeasurable (fun ω (j : Fin n) ↦ Y j ω) P :=
      aemeasurable_pi_lambda _ fun j ↦ (h_law j).aemeasurable
    have hcount : AEMeasurable (multinomialCount (fun j : Fin n ↦ Y j)) P :=
      (measurable_of_finite (Fin.wordHistogram (n := n) (m := m))).aemeasurable.comp_aemeasurable
        htuple
    exact hcount.nullMeasurableSet_preimage (measurableSet_singleton _)
  refine ⟨hnull.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hnull.aemeasurable (measurableSet_singleton k),
    measure_poissonizedMultinomialCount_eq L Y p hL hLY hY h_law k, Measure.pi_singleton]
  exact poissonMultinomialMass_eq_prodPoissonMass α p k

section PoissonSplit

variable (P) [IsProbabilityMeasure P]
variable {Z1 Z2 : Ω → ℕ} {lam1 lam2 : ℝ≥0}

/-- The singleton fiber of `(a, b) ↦ (a + b, a)` is either the singleton
`{(k, n - k)}` or empty, according to whether `k ≤ n`. -/
private theorem sumLeftSingletonPreimage (n k : ℕ) :
    (fun z : ℕ × ℕ ↦ (z.1 + z.2, z.1)) ⁻¹' ({(n, k)} : Set (ℕ × ℕ)) =
      if k ≤ n then ({(k, n - k)} : Set (ℕ × ℕ)) else ∅ := by
  -- Proof comment: identify the unique fiber point in the feasible branch, and rule out the
  -- infeasible branch by the inequality `k ≤ n` forced by any witness.
  ext z
  rcases z with ⟨a, b⟩
  by_cases hk : k ≤ n
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hk]
    constructor
    · intro hz
      rcases Prod.mk.inj hz with ⟨hab, ha⟩
      subst a
      have hb : b = n - k := by
        calc
          b = (k + b) - k := by rw [Nat.add_sub_cancel_left]
          _ = n - k := by rw [hab]
      simp [hb]
    · intro hz
      rcases Prod.mk.inj hz with ⟨ha, hb⟩
      subst a
      subst b
      simp [Nat.add_sub_of_le hk]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hk]
    constructor
    · intro hz
      rcases Prod.mk.inj hz with ⟨hab, ha⟩
      have : k ≤ n := by
        subst a
        calc
          k ≤ k + b := Nat.le_add_right _ _
          _ = n := hab
      exact (hk this).elim
    · intro hz
      exact False.elim hz

/-- The joint mass at `(n, k)` for the sum and first coordinate of two independent Poisson
variables is the product of the masses at `k` and `n - k` when `k ≤ n`, and zero otherwise. -/
private theorem sumLeftRectangleMass
    (hZ1 : HasLaw Z1 (poissonMeasure lam1) P)
    (hZ2 : HasLaw Z2 (poissonMeasure lam2) P)
    (hindep : IndepFun Z1 Z2 P)
    (n k : ℕ) :
    P.map (fun ω ↦ (Z1 ω + Z2 ω, Z1 ω)) ({n} ×ˢ ({k} : Set ℕ)) =
      if k ≤ n then
        poissonMeasure lam1 ({k} : Set ℕ) * poissonMeasure lam2 ({n - k} : Set ℕ)
      else 0 := by
  -- Express the rectangle as a singleton pair to compute its preimage.
  have hpair :
      AEMeasurable (fun ω ↦ (Z1 ω, Z2 ω)) P := hZ1.aemeasurable.prodMk hZ2.aemeasurable
  have hsumLeft :
      Measurable (fun z : ℕ × ℕ ↦ (z.1 + z.2, z.1)) := by
    fun_prop
  have hmap :
      (P.map (fun ω ↦ (Z1 ω, Z2 ω))).map (fun z : ℕ × ℕ ↦ (z.1 + z.2, z.1)) =
        P.map (fun ω ↦ (Z1 ω + Z2 ω, Z1 ω)) := by
    simpa [Function.comp_def] using
      AEMeasurable.map_map_of_aemeasurable (μ := P) (f := fun ω ↦ (Z1 ω, Z2 ω))
        (g := fun z : ℕ × ℕ ↦ (z.1 + z.2, z.1)) hsumLeft.aemeasurable hpair
  rw [← hmap, IndepFun.map_prod_eq_prod_map_map hZ1.aemeasurable hZ2.aemeasurable hindep,
    hZ1.map_eq, hZ2.map_eq, Set.singleton_prod_singleton]
  rw [Measure.map_apply hsumLeft (measurableSet_singleton (n, k))]
  rw [sumLeftSingletonPreimage]
  by_cases hk : k ≤ n
  · -- Proof comment: in the feasible branch the preimage is a singleton pair, so the product
    -- measure splits into the product of the singleton masses.
    simpa [hk, Set.singleton_prod_singleton] using
      (Measure.prod_prod (μ := poissonMeasure lam1) (ν := poissonMeasure lam2) ({k} : Set ℕ)
        ({n - k} : Set ℕ))
  · -- Proof comment: in the infeasible branch the preimage is empty, so the pushed-forward mass
    -- vanishes.
    simp [hk]

/-- The feasible joint singleton mass of the Poisson split equals the
Poisson singleton mass at the sum times the corresponding binomial mass. -/
private theorem poissonSplitSingletonMass_eq_binomial
    (lam1 lam2 : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    poissonMeasure lam1 ({k} : Set ℕ) * poissonMeasure lam2 ({n - k} : Set ℕ) =
      poissonMeasure (lam1 + lam2) ({n} : Set ℕ) *
        PMF.binomial (lam1 / (lam1 + lam2)) (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n
          (Fin.ofNat (n + 1) k) := by
  let q : ℝ≥0 := lam1 / (lam1 + lam2)
  have hq : q ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) bot_le
  let p : PMF (Fin 2) := PMF.binomial q hq 1
  let counts : Fin 2 → ℕ := ![n - k, k]
  have hmass := poissonMultinomialMass_eq_prodPoissonMass (α := lam1 + lam2) p counts
  have hsum_counts : ∑ i, counts i = n := by
    -- Proof comment: the two-cell count vector records `n - k` failures and `k` successes.
    simp [counts, hk]
  have hmulti : Nat.multinomial Finset.univ counts = n.choose k := by
    -- Proof comment: the two-cell multinomial coefficient is the usual binomial coefficient.
    calc
      Nat.multinomial Finset.univ counts = Nat.multinomial Finset.univ ![n - k, k] := by
        rfl
      _ = n.choose k := by
        rw [Nat.multinomial_univ_two]
        simpa [Nat.add_sub_of_le hk, hk, Nat.mul_comm] using
          (Nat.choose_eq_factorial_div_factorial hk).symm
  have hqmul : (lam1 + lam2) * q = lam1 := by
    -- Proof comment: the total rate times the split parameter recovers the left Poisson rate.
    dsimp [q]
    by_cases hsum : lam1 + lam2 = 0
    · have hlam1 : lam1 = 0 := by
        apply le_antisymm
        · calc
            lam1 ≤ lam1 + lam2 := le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)
            _ = 0 := hsum
        · exact bot_le
      simp [hlam1]
    · rw [mul_div_cancel₀ _ hsum]
  have hcomul : (lam1 + lam2) * (1 - q) = lam2 := by
    -- Proof comment: the complementary cell parameter recovers the right Poisson rate.
    dsimp [q]
    by_cases hsum : lam1 + lam2 = 0
    · have hlam1 : lam1 = 0 := by
        apply le_antisymm
        · calc
            lam1 ≤ lam1 + lam2 := le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)
            _ = 0 := hsum
        · exact bot_le
      have hlam2 : lam2 = 0 := by
        apply le_antisymm
        · calc
            lam2 ≤ lam1 + lam2 := le_add_of_nonneg_left (show 0 ≤ lam1 from bot_le)
            _ = 0 := hsum
        · exact bot_le
      simp [hlam1, hlam2]
    · have hcomp : 1 - lam1 / (lam1 + lam2) = lam2 / (lam1 + lam2) := by
        have htotal : lam1 / (lam1 + lam2) + lam2 / (lam1 + lam2) = 1 := by
          rw [← add_div]
          simpa [add_comm] using (div_self hsum : (lam1 + lam2) / (lam1 + lam2) = (1 : ℝ≥0))
        rw [tsub_eq_iff_eq_add_of_le hq]
        simpa [add_comm] using htotal.symm
      rw [hcomp, mul_div_cancel₀ _ hsum]
  have hp0 : p 0 = 1 - q := by
    -- Proof comment: the first binomial atom for one trial is the failure mass `1 - q`.
    simpa only [p, pow_one] using (PMF.binomial_apply_zero q hq 1)
  have hp1 : p 1 = q := by
    -- Proof comment: the second binomial atom for one trial is the success mass `q`.
    simpa [p] using (PMF.binomial_apply_last q hq 1)
  have hp0nn : (p 0).toNNReal = 1 - q := by
    rw [hp0]
    simp
  have hp1nn : (p 1).toNNReal = q := by
    rw [hp1]
    simp
  have hbin :
      PMF.binomial q hq n (Fin.ofNat (n + 1) k) =
        (q : ENNReal) ^ k * (1 - (q : ENNReal)) ^ (n - k) * (n.choose k : ENNReal) := by
    -- The bound on `k` identifies the finite index with `k` without modular wraparound.
    rw [PMF.binomial_apply, Fin.val_last,
      Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
  have hmass' :
      poissonMeasure lam1 ({k} : Set ℕ) * poissonMeasure lam2 ({n - k} : Set ℕ) =
        (q : ENNReal) ^ k *
          ((n.choose k : ENNReal) * ((1 - (q : ENNReal)) ^ (n - k) *
            poissonMeasure (lam1 + lam2) ({n} : Set ℕ))) := by
    -- Specialize the Poisson–multinomial factorization to counts `(n - k, k)`.
    simpa [counts, hp0, hp1, hp0nn, hp1nn, hsum_counts, hmulti, hqmul, hcomul,
      Fin.prod_univ_two, Fin.sum_univ_two, mul_assoc, mul_left_comm, mul_comm] using hmass.symm
  calc
    poissonMeasure lam1 ({k} : Set ℕ) * poissonMeasure lam2 ({n - k} : Set ℕ)
      = (q : ENNReal) ^ k *
          ((n.choose k : ENNReal) * ((1 - (q : ENNReal)) ^ (n - k) *
            poissonMeasure (lam1 + lam2) ({n} : Set ℕ))) := hmass'
    _ = poissonMeasure (lam1 + lam2) ({n} : Set ℕ) *
          PMF.binomial q hq n (Fin.ofNat (n + 1) k) := by
          -- Proof comment: finish by rewriting the explicit binomial factor and commuting the
          -- scalar factors into the target order.
          rw [hbin]
          ac_rfl

/-- The conditional singleton mass of `Z₁` given `Z₁ + Z₂ = n` is the
corresponding binomial mass on `ℕ`, with the impossible branch `k > n` equal to `0`. -/
private theorem condDistribPoissonLeftGivenSumSingletonMass
    (hZ1 : HasLaw Z1 (poissonMeasure lam1) P)
    (hZ2 : HasLaw Z2 (poissonMeasure lam2) P)
    (hindep : IndepFun Z1 Z2 P)
    (n k : ℕ)
    (hn : P.map (fun ω ↦ Z1 ω + Z2 ω) {n} ≠ 0) :
    condDistrib Z1 (fun ω ↦ Z1 ω + Z2 ω) P n ({k} : Set ℕ) =
      if k ≤ n then
        PMF.binomial (lam1 / (lam1 + lam2)) (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n
          (Fin.ofNat (n + 1) k)
      else 0 := by
  let Z1m : Ω → ℕ := hZ1.aemeasurable.mk Z1
  let Xm : Ω → ℕ := fun ω ↦ Z1m ω + Z2 ω
  have hZ1_ae : Z1 =ᵐ[P] Z1m := hZ1.aemeasurable.ae_eq_mk
  have hXm_ae : (fun ω ↦ Z1 ω + Z2 ω) =ᵐ[P] Xm := by
    -- Proof comment: the measurable representative for `Z₁` induces the corresponding
    -- measurable representative for the sum variable.
    filter_upwards [hZ1_ae] with ω hω
    simp [Xm, Z1m, hω]
  have hZ1m : HasLaw Z1m (poissonMeasure lam1) P := hZ1.congr hZ1_ae.symm
  have hindep_m : IndepFun Z1m Z2 P := hindep.congr hZ1_ae Filter.EventuallyEq.rfl
  have hn_m : P.map Xm {n} ≠ 0 := by
    -- Proof comment: transport the nonzero denominator to the measurable representative of
    -- the sum variable.
    have hmap : P.map (fun ω ↦ Z1 ω + Z2 ω) = P.map Xm := Measure.map_congr hXm_ae
    simpa [hmap] using hn
  rw [condDistrib_congr_left hZ1_ae, condDistrib_congr_right hXm_ae]
  by_cases hk : k ≤ n
  · -- Factor the joint mass and cancel the nonzero mass of the sum at `n`.
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hZ1.aemeasurable.measurable_mk _ hn_m]
    rw [sumLeftRectangleMass (P := P) hZ1m hZ2 hindep_m n k]
    rw [if_pos hk, if_pos hk]
    rw [poissonSplitSingletonMass_eq_binomial lam1 lam2 hk]
    have hsumlaw : HasLaw Xm (poissonMeasure (lam1 + lam2)) P :=
      hindep_m.hasLaw_add_poissonMeasure hZ1m hZ2
    have hden :
        P.map Xm ({n} : Set ℕ) = poissonMeasure (lam1 + lam2) ({n} : Set ℕ) := by
      -- Proof comment: identify the denominator with the singleton mass of the Poisson sum law.
      simpa [Xm] using congrArg (fun μ => μ ({n} : Set ℕ)) hsumlaw.map_eq
    have hden_ne : poissonMeasure (lam1 + lam2) ({n} : Set ℕ) ≠ 0 := by
      simpa [hden] using hn_m
    rw [hden, ← mul_assoc, ENNReal.inv_mul_cancel hden_ne (measure_ne_top _ _), one_mul]
  · -- Proof comment: the infeasible singleton event `Z₁ = k` inside `Z₁ + Z₂ = n` has zero mass.
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hZ1.aemeasurable.measurable_mk _ hn_m]
    rw [sumLeftRectangleMass (P := P) hZ1m hZ2 hindep_m n k]
    simp [hk]

/-- The singleton preimage of `Fin.val` is feasible exactly when
the target singleton lies in `{0, …, n}`. -/
private theorem finVal_singletonPreimage (n k : ℕ) :
    Fin.val ⁻¹' ({k} : Set ℕ) =
      if k ≤ n then ({Fin.ofNat (n + 1) k} : Set (Fin (n + 1))) else ∅ := by
  -- Proof comment: `Fin.val` hits `k` at exactly one point when `k ≤ n`, and misses it otherwise.
  ext i
  by_cases hk : k ≤ n
  · simp [hk, Fin.ext_iff, Fin.ofNat_eq_cast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
  · constructor
    · intro hi
      have : (i : ℕ) = k := by simpa using hi
      exact (hk (by simpa [this] using Nat.lt_succ_iff.mp i.isLt)).elim
    · intro hi
      simp [hk] at hi

-- Proof sketch: combine the Poisson laws of `Z₁` and `Z₂` with independence to identify the law
-- of `Z₁ + Z₂`, then compute the conditional point masses given `Z₁ + Z₂ = n`. These point masses
-- agree with the canonical binomial `PMF`, so the conditional law itself is the corresponding
-- measure on `ℕ`.
/-- If `Z₁` and `Z₂` are independent Poisson random variables with parameters `λ₁`
and `λ₂`, then, whenever `P[Z₁ + Z₂ = n] > 0`, the conditional law of `Z₁` given `Z₁ + Z₂ = n`
is the binomial distribution with parameters `n` and `λ₁ / (λ₁ + λ₂)`, viewed as a measure on
`ℕ` via the canonical inclusion `Fin (n + 1) → ℕ`. -/
theorem condDistrib_poisson_left_given_sum_eq_binomial
    (hZ1 : HasLaw Z1 (poissonMeasure lam1) P)
    (hZ2 : HasLaw Z2 (poissonMeasure lam2) P)
    (hindep : IndepFun Z1 Z2 P)
    (n : ℕ)
    (hn : P.map (fun ω ↦ Z1 ω + Z2 ω) {n} ≠ 0) :
    condDistrib Z1 (fun ω ↦ Z1 ω + Z2 ω) P n =
      ((PMF.binomial (lam1 / (lam1 + lam2)) (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n).map
        Fin.val).toMeasure :=
  by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [condDistribPoissonLeftGivenSumSingletonMass (P := P) hZ1 hZ2 hindep n k hn]
  rw [PMF.toMeasure_map_apply (p := PMF.binomial (lam1 / (lam1 + lam2))
    (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n) (f := Fin.val)
    (hf := measurable_of_countable Fin.val) (hs := measurableSet_singleton k)]
  rw [finVal_singletonPreimage]
  by_cases hk : k ≤ n
  · rw [if_pos hk, if_pos hk]
    exact
      (PMF.toMeasure_apply_singleton
        (PMF.binomial (lam1 / (lam1 + lam2)) (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n)
        (Fin.ofNat (n + 1) k) (measurableSet_singleton _)).symm
  · simp [hk]

/-- If two independent Poisson variables have rates `λ₁` and `λ₂`, then at any atom `n`
of their sum with nonzero mass, the first variable's conditional mass at `k ≤ n` is the
`Binomial(n, λ₁ / (λ₁ + λ₂))` mass at the index corresponding to `k`. -/
theorem condDistrib_poisson_left_given_sum_apply_singleton
    (hZ1 : HasLaw Z1 (poissonMeasure lam1) P)
    (hZ2 : HasLaw Z2 (poissonMeasure lam2) P)
    (hindep : IndepFun Z1 Z2 P)
    (n k : ℕ) (hk : k ≤ n)
    (hn : P.map (fun ω ↦ Z1 ω + Z2 ω) {n} ≠ 0) :
    condDistrib Z1 (fun ω ↦ Z1 ω + Z2 ω) P n {k} =
      PMF.binomial (lam1 / (lam1 + lam2)) (div_le_one_of_le₀
            (le_add_of_nonneg_right (show 0 ≤ lam2 from bot_le)) (show 0 ≤ lam1 + lam2 from bot_le)) n
        (Fin.ofNat (n + 1) k) :=
  by
  -- Proof comment: specialize the private singleton-mass computation to the feasible branch.
  simpa [hk, if_pos hk] using
    condDistribPoissonLeftGivenSumSingletonMass (P := P) hZ1 hZ2 hindep n k hn

end PoissonSplit

end ProbabilityTheory
