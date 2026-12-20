/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.EmpiricalDistribution
public import ReasLib.Probability.Distributions.Multinomial.Bounds
public import ReasLib.Probability.Entropy.DiscreteKL
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import ReasLib.Probability.Distributions.Multinomial
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Probabilities of empirical types

For independent letters of law `μ` on a finite alphabet `S`, a realized
empirical law `ν` has a multinomial probability. When `ν` is absolutely
continuous with respect to `μ`, this probability equals the probability of
the same type under sampling from `ν` itself, multiplied by
`exp (-n * klDiv ν μ)`. It vanishes when absolute continuity fails.

The resulting upper bound is the exponential factor, and the lower bound
is that factor times `(n + 1)⁻¹` raised to the cardinality of the alphabet.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

universe u

namespace ProbabilityTheory

variable {S : Type u} [MeasurableSpace S]

/-- After encoding a finite alphabet by `Fin (Fintype.card S)`, the
multinomial count is the empirical count of the decoded symbol. -/
private theorem multinomialCount_encoded_eq_empiricalCount [Fintype S] [DecidableEq S]
    (n : ℕ) (y : Fin n → S) (i : Fin (Fintype.card S)) :
    multinomialCount (fun j (ω : Fin n → S) ↦ Fintype.equivFin S (ω j)) y i =
      empiricalCount n y ((Fintype.equivFin S).symm i) := by
  calc
    multinomialCount (fun j (ω : Fin n → S) ↦ Fintype.equivFin S (ω j)) y i
      = (Finset.univ.filter fun j : Fin n ↦ y j = (Fintype.equivFin S).symm i).card := by
          change (Finset.univ.filter fun j : Fin n ↦ Fintype.equivFin S (y j) = i).card = _
          congr 1
          ext j
          simp [← (Fintype.equivFin S).eq_symm_apply]
    _ = empiricalCount n y ((Fintype.equivFin S).symm i) := by
      exact (Fintype.card_subtype (fun j : Fin n ↦ y j = (Fintype.equivFin S).symm i)).symm

/-- The probability that an i.i.d. word with letter law `μ` has empirical distribution `ν`. -/
@[expose] def empiricalDistributionProbability [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) (n : ℕ)
    (ν : ProbabilityMeasure S) : ENNReal :=
  ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) : Measure (Fin n → S))
    (empiricalDistributionEvent n ν)

/-- Expanding `empiricalDistributionProbability μ n ν` gives the product-law mass of the event that
the empirical distribution equals `ν`. -/
theorem empiricalDistributionProbability_def
    [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) (n : ℕ) (ν : ProbabilityMeasure S) :
    empiricalDistributionProbability μ n ν =
      ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) :
        Measure (Fin n → S)) (empiricalDistributionEvent n ν) := rfl

/-- After encoding the finite alphabet by `Fin (Fintype.card S)`, the
empirical-distribution event becomes the singleton level set of the encoded multinomial count. -/
private theorem empiricalDistributionEvent_eq_encodedMultinomialSingleton
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν) :
    empiricalDistributionEvent n ν =
      {y : Fin n → S |
        multinomialCount (fun j (ω : Fin n → S) ↦ Fintype.equivFin S (ω j)) y =
          fun i : Fin (Fintype.card S) ↦ empiricalCount n x ((Fintype.equivFin S).symm i)} := by
  rw [empiricalDistributionEvent_eq_countLevelSet hx]
  ext y
  constructor
  · intro hy
    -- Proof comment: the encoded histogram records exactly the empirical counts of the decoded
    -- symbols, so equal count functions give the encoded singleton identity coordinatewise.
    ext i
    have hcoord :=
      congrArg (fun k : S → ℕ ↦ k ((Fintype.equivFin S).symm i)) hy
    simpa [multinomialCount_encoded_eq_empiricalCount] using hcoord
  · intro hy
    -- Proof comment: decode each encoded coordinate at `Fintype.equivFin S a` to recover the
    -- original empirical counts on the alphabet `S`.
    ext a
    have hcoord :=
      congrArg (fun k : Fin (Fintype.card S) → ℕ ↦ k (Fintype.equivFin S a)) hy
    simpa [multinomialCount_encoded_eq_empiricalCount] using hcoord

/-- The encoded coordinate maps under the product law are independent and
each has the pushed-forward one-letter law. -/
private theorem encodedCoordinateHasLaw
    [Fintype S] [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) (n : ℕ) :
    iIndepFun
        (fun j (ω : Fin n → S) ↦ Fintype.equivFin S (ω j))
        ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) :
          Measure (Fin n → S)) ∧
      ∀ j : Fin n,
        HasLaw
          (fun ω : Fin n → S ↦ Fintype.equivFin S (ω j))
          ((((μ : Measure S).toPMF).map (Fintype.equivFin S)).toMeasure)
          ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) :
            Measure (Fin n → S)) := by
  classical
  let P : Measure (Fin n → S) :=
    ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) :
      Measure (Fin n → S))
  let e : S → Fin (Fintype.card S) := Fintype.equivFin S
  have he_meas : Measurable e := measurable_of_finite e
  constructor
  · -- Proof comment: the product coordinates are independent, and composing every coordinate with
    -- the fixed encoding map preserves that finite-product independence.
    simpa [P, e] using
      (iIndepFun_pi
        (μ := fun _ : Fin n ↦ (μ : Measure S))
        (X := fun _ : Fin n ↦ e)
        (fun _ ↦ he_meas.aemeasurable))
  · intro j
    have hEval : HasLaw (Function.eval j) (μ : Measure S) P := by
      -- Proof comment: under the product law, every coordinate evaluation has the original
      -- one-letter law `μ`.
      simpa [P] using
        (MeasurePreserving.hasLaw
          (measurePreserving_eval (fun _ : Fin n ↦ (μ : Measure S)) j))
    have hEncode :
        HasLaw e ((((μ : Measure S).toPMF).map e).toMeasure) (μ : Measure S) := by
      -- Proof comment: pushing `μ` forward along the encoding map is exactly the mapped PMF
      -- converted back to a measure.
      refine ⟨he_meas.aemeasurable, ?_⟩
      calc
        (μ : Measure S).map e = ((((μ : Measure S).toPMF).toMeasure).map e) := by
          rw [Measure.toPMF_toMeasure]
        _ = ((((μ : Measure S).toPMF).map e).toMeasure) := by
          exact PMF.toMeasure_map (f := e) ((μ : Measure S).toPMF) he_meas
    exact HasLaw.comp hEncode hEval

/-- Once a realizing word `x` is fixed, the empirical-distribution event
has the exact multinomial mass of the encoded histogram of `x`. -/
private theorem empiricalDistributionProbability_eq_multinomialMass
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {μ ν : ProbabilityMeasure S} {n : ℕ} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν) :
    empiricalDistributionProbability μ n ν =
      (Nat.multinomial Finset.univ
        (fun i : Fin (Fintype.card S) ↦
          empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
        ∏ i : Fin (Fintype.card S),
          ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) i) ^
            empiricalCount n x ((Fintype.equivFin S).symm i) := by
  classical
  let P : Measure (Fin n → S) :=
    ((ProbabilityMeasure.pi fun _ : Fin n ↦ μ : ProbabilityMeasure (Fin n → S)) :
      Measure (Fin n → S))
  let e : S → Fin (Fintype.card S) := Fintype.equivFin S
  let X : Fin n → (Fin n → S) → Fin (Fintype.card S) := fun j ω ↦ e (ω j)
  let k : Fin (Fintype.card S) → ℕ := fun i ↦ empiricalCount n x ((Fintype.equivFin S).symm i)
  have hk : ∑ i, k i = n := by
    -- Proof comment: the encoded histogram is just a reindexing of the empirical counts of `x`.
    have hReindex :
        (∑ a : S, empiricalCount n x a) =
          ∑ i : Fin (Fintype.card S), empiricalCount n x ((Fintype.equivFin S).symm i) := by
      refine Fintype.sum_equiv (Fintype.equivFin S)
        (fun a : S ↦ empiricalCount n x a)
        (fun i : Fin (Fintype.card S) ↦ empiricalCount n x ((Fintype.equivFin S).symm i)) ?_
      intro a
      simp
    calc
      ∑ i, k i = ∑ a : S, empiricalCount n x a := by
        simpa [k] using hReindex.symm
      _ = n := sum_empiricalCount n x
  obtain ⟨hIndep, hLaw⟩ := encodedCoordinateHasLaw (μ := μ) (n := n)
  -- Proof comment: rewrite the empirical-distribution event as the encoded singleton count event
  -- and apply the imported multinomial point-mass theorem to the encoded coordinates.
  rw [empiricalDistributionProbability_def,
    empiricalDistributionEvent_eq_encodedMultinomialSingleton (x := x) hx]
  change P {y | multinomialCount X y = k} = _
  have hfiber : {y | multinomialCount X y = k} = multinomialCount X ⁻¹' {k} := by
    ext y
    simp
  rw [hfiber]
  exact multinomialCount_preimage_singleton_eq_multinomial_of_sum_eq
    (((μ : Measure S).toPMF).map e) X hIndep hLaw k hk

/-- Under a realizing word `x`, the encoded singleton mass of `ν`
coincides with the normalized empirical count of the decoded symbol. -/
private theorem encodedHistogramMass_eq_countRatio
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν)
    (i : Fin (Fintype.card S)) :
    ((((ν : Measure S).toPMF).map (Fintype.equivFin S)) i) =
      ((empiricalCount n x ((Fintype.equivFin S).symm i) : ℕ) : ENNReal) / (n : ENNReal) := by
  let e : S → Fin (Fintype.card S) := Fintype.equivFin S
  obtain ⟨_, hCount⟩ := mem_empiricalDistributionEvent_iff.mp hx
  -- Proof comment: decode the encoded singleton by `Fintype.equivFin` and then use the empirical
  -- singleton-mass formula already recorded in `mem_empiricalDistributionEvent_iff`.
  calc
    ((((ν : Measure S).toPMF).map e) i)
        = ∑ a : S, if i = e a then ((ν : Measure S).toPMF) a else 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_congr rfl (fun a _ ↦ by simp)
    _ = ((ν : Measure S).toPMF) ((Fintype.equivFin S).symm i) := by
          rw [Finset.sum_eq_single ((Fintype.equivFin S).symm i)]
          · simp [e]
          · intro a ha hne
            have hei : e a ≠ i := by
              intro hei
              apply hne
              exact (Fintype.equivFin S).injective (by simpa [e] using hei)
            by_cases hEq : i = e a
            · exact False.elim (hei hEq.symm)
            · simp [hEq]
          · intro hmem
            simp at hmem
    _ = (ν : Measure S) {(Fintype.equivFin S).symm i} := by
          rw [Measure.toPMF_apply]
    _ = ((empiricalCount n x ((Fintype.equivFin S).symm i) : ℕ) : ENNReal) / (n : ENNReal) :=
          hCount _

/-- Encoding a finite alphabet by `Fintype.equivFin` preserves the
singleton mass of a probability measure. -/
private theorem toPMF_map_equivFin_apply
    [Fintype S] [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) (a : S) :
    ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) (Fintype.equivFin S a)) =
      (μ : Measure S) {a} := by
  classical
  -- Proof comment: the encoded atom `Fintype.equivFin S a` has the unique preimage `a`.
  calc
    ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) (Fintype.equivFin S a))
        = ∑ b : S,
            if Fintype.equivFin S a = Fintype.equivFin S b then ((μ : Measure S).toPMF) b else 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_congr rfl (fun b _ ↦ by simp)
    _ = ((μ : Measure S).toPMF) a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            have hne : Fintype.equivFin S a ≠ Fintype.equivFin S b := by
              intro hEq
              exact hba ((Fintype.equivFin S).injective hEq.symm)
            simp [hne]
          · intro ha
            simp at ha
    _ = (μ : Measure S) {a} := by
          rw [Measure.toPMF_apply]

/-- If `ν` is not absolutely continuous with respect to `μ`, then every
word realizing `ν` has zero product-law mass under `μ`. -/
theorem empiricalDistributionProbability_eq_zero_of_not_absolutelyContinuous
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {μ ν : ProbabilityMeasure S} {n : ℕ} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν)
    (h_not_ac : ¬ (ν : Measure S) ≪ (μ : Measure S)) :
    empiricalDistributionProbability μ n ν = 0 := by
  classical
  obtain ⟨a, hμa, hνa⟩ :=
    exists_singleton_mass_witness_of_not_absolutelyContinuous μ ν h_not_ac
  obtain ⟨hn, hCount⟩ := mem_empiricalDistributionEvent_iff.mp hx
  have hCountNeZero : empiricalCount n x a ≠ 0 := by
    intro hZero
    have hZeroRatio :
        ((empiricalCount n x a : ℕ) : ENNReal) / (n : ENNReal) = 0 := by
      simp [hZero]
    have hνzero : (ν : Measure S) {a} = 0 := (hCount a).trans hZeroRatio
    exact hνa hνzero
  have hEncodedZero :
      ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) (Fintype.equivFin S a)) = 0 := by
    simpa [hμa] using toPMF_map_equivFin_apply (μ := μ) a
  have hProdZero :
      (∏ i : Fin (Fintype.card S),
          ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) i) ^
            empiricalCount n x ((Fintype.equivFin S).symm i)) = 0 := by
    refine Finset.prod_eq_zero_iff.mpr ?_
    refine ⟨Fintype.equivFin S a, Finset.mem_univ _, ?_⟩
    simpa [hEncodedZero, hCountNeZero]
  calc
    empiricalDistributionProbability μ n ν
      = (Nat.multinomial Finset.univ
          (fun i : Fin (Fintype.card S) ↦
            empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
          ∏ i : Fin (Fintype.card S),
            ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) i) ^
              empiricalCount n x ((Fintype.equivFin S).symm i) := by
          rw [empiricalDistributionProbability_eq_multinomialMass (μ := μ) hx]
    _ = 0 := by
          rw [hProdZero]
          simp

/-- Converting a normalized count ratio `c / n` from `ENNReal` to `ℝ`
gives the expected real quotient. -/
private theorem countRatio_toReal_eq {n c : ℕ} (hn : n ≠ 0) :
    ((((c : ℕ) : ENNReal) / (n : ENNReal)).toReal) = (c : ℝ) / n := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The self-law probability of a realized empirical histogram is bounded
below by the prefactor `(n + 1)^{-#S}`. -/
theorem empiricalDistributionProbability_self_ge_lowerPrefactor
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν) :
    empiricalLowerPrefactor S n ≤ empiricalDistributionProbability ν n ν := by
  have hk :
      ∑ i : Fin (Fintype.card S),
        empiricalCount n x ((Fintype.equivFin S).symm i) = n := by
    have hReindex :
        (∑ a : S, empiricalCount n x a) =
          ∑ i : Fin (Fintype.card S), empiricalCount n x ((Fintype.equivFin S).symm i) := by
      refine Fintype.sum_equiv (Fintype.equivFin S)
        (fun a : S ↦ empiricalCount n x a)
        (fun i : Fin (Fintype.card S) ↦ empiricalCount n x ((Fintype.equivFin S).symm i)) ?_
      intro a
      simp
    calc
      ∑ i : Fin (Fintype.card S), empiricalCount n x ((Fintype.equivFin S).symm i)
        = ∑ a : S, empiricalCount n x a := by
            simpa using hReindex.symm
      _ = n := sum_empiricalCount n x
  have hbound :
      empiricalLowerPrefactor (Fin (Fintype.card S)) n ≤
        (Nat.multinomial Finset.univ
          (fun i : Fin (Fintype.card S) ↦
            empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
          ∏ i : Fin (Fintype.card S),
            (((empiricalCount n x ((Fintype.equivFin S).symm i) : ℕ) : ENNReal) /
              (n : ENNReal)) ^
              empiricalCount n x ((Fintype.equivFin S).symm i) :=
    multinomial_selfMass_ge_lowerPrefactor
      (fun i : Fin (Fintype.card S) ↦ empiricalCount n x ((Fintype.equivFin S).symm i)) hk
  -- Proof comment: rewrite the exact self-law mass in encoded coordinates, replace every encoded
  -- singleton mass by the normalized empirical count, and apply the encoded lower bound.
  calc
    empiricalLowerPrefactor S n = empiricalLowerPrefactor (Fin (Fintype.card S)) n := by
      simp [empiricalLowerPrefactor]
    _ ≤
        (Nat.multinomial Finset.univ
          (fun i : Fin (Fintype.card S) ↦
            empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
          ∏ i : Fin (Fintype.card S),
            (((empiricalCount n x ((Fintype.equivFin S).symm i) : ℕ) : ENNReal) /
              (n : ENNReal)) ^
              empiricalCount n x ((Fintype.equivFin S).symm i) := hbound
    _ = empiricalDistributionProbability ν n ν := by
        rw [empiricalDistributionProbability_eq_multinomialMass (μ := ν) hx]
        refine congrArg (fun t : ENNReal ↦
          (Nat.multinomial Finset.univ
            (fun i : Fin (Fintype.card S) ↦
              empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) * t) ?_
        refine Finset.prod_congr rfl ?_
        intro i hi
        rw [encodedHistogramMass_eq_countRatio (x := x) hx i]

/-- The exact multinomial mass can be rewritten directly as the
multinomial coefficient times the singleton-mass product on the original alphabet `S`. -/
theorem empiricalDistributionProbability_eq_multinomialMass_prod_singleton
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {μ ν : ProbabilityMeasure S} {n : ℕ} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν) :
    empiricalDistributionProbability μ n ν =
      (Nat.multinomial Finset.univ
        (fun i : Fin (Fintype.card S) ↦
          empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
        ∏ a : S, ((μ : Measure S) {a}) ^ empiricalCount n x a := by
  let k : Fin (Fintype.card S) → ℕ := fun i ↦ empiricalCount n x ((Fintype.equivFin S).symm i)
  -- Proof comment: first rewrite the exact mass using the encoded alphabet `Fin (Fintype.card S)`.
  calc
    empiricalDistributionProbability μ n ν
      = (Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i : Fin (Fintype.card S),
            ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) i) ^ k i := by
            simpa [k] using empiricalDistributionProbability_eq_multinomialMass (μ := μ) (x := x) hx
    _ = (Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i : Fin (Fintype.card S),
            ((μ : Measure S) {(Fintype.equivFin S).symm i}) ^ k i := by
            refine congrArg (fun t : ENNReal ↦ (Nat.multinomial Finset.univ k : ENNReal) * t) ?_
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [show ((((μ : Measure S).toPMF).map (Fintype.equivFin S)) i) =
                (μ : Measure S) {(Fintype.equivFin S).symm i} by
                simpa using toPMF_map_equivFin_apply (μ := μ) ((Fintype.equivFin S).symm i)]
    _ = (Nat.multinomial Finset.univ k : ENNReal) *
          ∏ a : S, ((μ : Measure S) {a}) ^ empiricalCount n x a := by
            refine congrArg (fun t : ENNReal ↦ (Nat.multinomial Finset.univ k : ENNReal) * t) ?_
            simpa [k] using
              (Equiv.prod_comp (Fintype.equivFin S).symm
                (fun a : S ↦ ((μ : Measure S) {a}) ^ empiricalCount n x a))

/-- If the atom masses of `ν` are the normalized counts of a realized
histogram, then the corresponding singleton-mass product for `μ` is obtained by scaling the
singleton-mass product for `ν` by `exp (-n * klDiv)`. -/
private theorem singletonMassProduct_eq_expNegKlFactor
    [Fintype S] [MeasurableSingletonClass S]
    {μ ν : ProbabilityMeasure S} {n : ℕ} (c : S → ℕ)
    (hn : n ≠ 0)
    (hcount : ∀ a : S, (ν : Measure S) {a} = ((c a : ℕ) : ENNReal) / (n : ENNReal))
    (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    ENNReal.ofReal
        (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal)) *
        ∏ a : S, ((ν : Measure S) {a}) ^ c a
      =
    ∏ a : S, ((μ : Measure S) {a}) ^ c a := by
  classical
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  have hcountReal :
      ∀ a : S, ((ν : Measure S) {a}).toReal = (c a : ℝ) / n := by
    intro a
    rw [hcount a]
    simpa using countRatio_toReal_eq (n := n) (c := c a) hn
  have hexponent :
      -(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal =
        ∑ a : S,
          (c a : ℝ) *
            (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal) := by
    rw [InformationTheory.klDiv_toReal_eq_sum_logRatio_of_absolutelyContinuous (μ := μ) (ν := ν) h_ac]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    -- Proof comment: only the scalar coefficient `((ν {a}).toReal)` is rewritten to `c a / n`;
    -- the logarithmic term stays on the original singleton masses.
    have hterm :
        -(n : ℝ) *
            (((ν : Measure S) {a}).toReal *
              (Real.log ((ν : Measure S) {a}).toReal -
                Real.log ((μ : Measure S) {a}).toReal)) =
          (c a : ℝ) *
            (Real.log ((μ : Measure S) {a}).toReal -
              Real.log ((ν : Measure S) {a}).toReal) := by
      rw [hcountReal a]
      field_simp [hnReal]
      ring
    exact hterm
  have hμatom_ne_top : ∀ a : S, (μ : Measure S) {a} ≠ ⊤ := by
    intro a
    have hle :
        (μ : Measure S) {a} ≤ (μ : Measure S) Set.univ := by
      exact measure_mono (by intro x hx; simp)
    have hone : (μ : Measure S) Set.univ = 1 := by simp
    exact ne_of_lt (lt_of_le_of_lt (hone ▸ hle) ENNReal.one_lt_top)
  have hνatom_ne_top : ∀ a : S, (ν : Measure S) {a} ≠ ⊤ := by
    intro a
    have hle :
        (ν : Measure S) {a} ≤ (ν : Measure S) Set.univ := by
      exact measure_mono (by intro x hx; simp)
    have hone : (ν : Measure S) Set.univ = 1 := by simp
    exact ne_of_lt (lt_of_le_of_lt (hone ▸ hle) ENNReal.one_lt_top)
  have hfactor :
      ∀ a : S,
        ENNReal.ofReal
            (Real.exp
              ((c a : ℝ) *
                (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal))) *
            ((ν : Measure S) {a}) ^ c a
          =
        ((μ : Measure S) {a}) ^ c a := by
    intro a
    by_cases hca : c a = 0
    · -- Proof comment: zero-count coordinates contribute the trivial factor `1`.
      simp [hca]
    · have hc_pos : 0 < c a := Nat.pos_of_ne_zero hca
      have hνatom_ne_zero : (ν : Measure S) {a} ≠ 0 := by
        rw [hcount a, ENNReal.div_ne_zero]
        exact ⟨by exact_mod_cast hca, ENNReal.natCast_ne_top n⟩
      have hμatom_ne_zero : (μ : Measure S) {a} ≠ 0 := by
        intro hμ0
        exact hνatom_ne_zero (h_ac hμ0)
      have hνreal_pos : 0 < ((ν : Measure S) {a}).toReal := by
        rw [hcountReal a]
        positivity
      have hμreal_pos : 0 < ((μ : Measure S) {a}).toReal :=
        ENNReal.toReal_pos hμatom_ne_zero (hμatom_ne_top a)
      have hexp :
          Real.exp
              ((c a : ℝ) *
                (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal))
            =
          ((((μ : Measure S) {a}).toReal / ((ν : Measure S) {a}).toReal) ^ c a) := by
        rw [show ((c a : ℝ) *
            (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal)) =
              (c a : ℕ) *
                (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal) by
              norm_num]
        rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hμreal_pos, Real.exp_log hνreal_pos]
      have hratio :
          ENNReal.ofReal
              (((μ : Measure S) {a}).toReal / ((ν : Measure S) {a}).toReal)
            =
          (μ : Measure S) {a} / (ν : Measure S) {a} := by
        rw [ENNReal.ofReal_div_of_pos hνreal_pos, ENNReal.ofReal_toReal (hμatom_ne_top a),
          ENNReal.ofReal_toReal (hνatom_ne_top a)]
      -- Proof comment: on positive-count coordinates, the exponential factor is exactly the
      -- ratio `(μ {a} / ν {a}) ^ c a`, so multiplying by `ν {a} ^ c a` cancels to `μ {a} ^ c a`.
      calc
        ENNReal.ofReal
            (Real.exp
              ((c a : ℝ) *
                (Real.log ((μ : Measure S) {a}).toReal - Real.log ((ν : Measure S) {a}).toReal))) *
            ((ν : Measure S) {a}) ^ c a
          = ENNReal.ofReal
              ((((μ : Measure S) {a}).toReal / ((ν : Measure S) {a}).toReal) ^ c a) *
              ((ν : Measure S) {a}) ^ c a := by
                rw [hexp]
        _ = (ENNReal.ofReal
              (((μ : Measure S) {a}).toReal / ((ν : Measure S) {a}).toReal)) ^ c a *
              ((ν : Measure S) {a}) ^ c a := by
                rw [ENNReal.ofReal_pow]
                positivity
        _ = (((μ : Measure S) {a} / (ν : Measure S) {a}) ^ c a) * ((ν : Measure S) {a}) ^ c a := by
                rw [hratio]
        _ = (((μ : Measure S) {a} / (ν : Measure S) {a}) * (ν : Measure S) {a}) ^ c a := by
                rw [← mul_pow]
        _ = ((μ : Measure S) {a}) ^ c a := by
                congr 1
                exact ENNReal.div_mul_cancel hνatom_ne_zero (hνatom_ne_top a)
  -- Proof comment: rewrite the global exponential factor as a finite product and then cancel
  -- each atomwise ratio against the corresponding `ν`-mass power.
  calc
    ENNReal.ofReal
        (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal)) *
        ∏ a : S, ((ν : Measure S) {a}) ^ c a
      = (∏ a : S,
          ENNReal.ofReal
            (Real.exp
              ((c a : ℝ) *
                (Real.log ((μ : Measure S) {a}).toReal -
                  Real.log ((ν : Measure S) {a}).toReal)))) *
          ∏ a : S, ((ν : Measure S) {a}) ^ c a := by
            rw [hexponent, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
            intro a ha
            exact Real.exp_nonneg _
    _ = ∏ a : S,
          (ENNReal.ofReal
              (Real.exp
                ((c a : ℝ) *
                  (Real.log ((μ : Measure S) {a}).toReal -
                    Real.log ((ν : Measure S) {a}).toReal))) *
            ((ν : Measure S) {a}) ^ c a) := by
            rw [Finset.prod_mul_distrib]
    _ = ∏ a : S, ((μ : Measure S) {a}) ^ c a := by
            refine Finset.prod_congr rfl ?_
            intro a ha
            exact hfactor a

/-- Once the KL divergence is finite, the real exponential factor agrees
with the `EReal.exp` surface used in the statement. -/
private theorem ennrealExp_eq_erealExp_negNatMulKlDiv
    {μ ν : ProbabilityMeasure S} {n : ℕ}
    (hkl_ne_top : klDiv (ν : Measure S) (μ : Measure S) ≠ ⊤) :
    ENNReal.ofReal
        (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal)) =
      EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
  calc
    ENNReal.ofReal
        (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal))
      = EReal.exp ((-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal : ℝ) : EReal) := by
          rw [EReal.exp_coe]
    _ = EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
          congr 1
          rw [← EReal.coe_ennreal_toReal hkl_ne_top]
          norm_num [EReal.coe_mul]

/-- On the absolutely continuous branch, the exact `μ`-mass of a realized
empirical histogram is the self-law mass times `exp (-n * klDiv)`. -/
theorem empiricalDistributionProbability_eq_selfProbability_mul_expNegKl
    [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {μ ν : ProbabilityMeasure S} {n : ℕ} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν)
    (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    empiricalDistributionProbability μ n ν =
      empiricalDistributionProbability ν n ν *
        EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
  obtain ⟨hn, hcount⟩ := mem_empiricalDistributionEvent_iff.mp hx
  have hkl_ne_top : klDiv (ν : Measure S) (μ : Measure S) ≠ ⊤ := by
    rw [InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous (μ := μ) (ν := ν) h_ac]
    simpa using
      (ENNReal.sum_ne_top).2 (fun a (_ : a ∈ (Finset.univ : Finset S)) ↦
        (ENNReal.ofReal_ne_top :
          ENNReal.ofReal
              (((μ : Measure S) {a}).toReal *
                klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) ≠ ⊤))
  -- Proof comment: rewrite both exact histogram masses with the same multinomial coefficient,
  -- use the KL product identity to swap the singleton products, and then convert the
  -- exponential factor to the `EReal.exp` surface from the statement.
  calc
    empiricalDistributionProbability μ n ν
      = (Nat.multinomial Finset.univ
          (fun i : Fin (Fintype.card S) ↦
            empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
          ∏ a : S, ((μ : Measure S) {a}) ^ empiricalCount n x a := by
            simpa using
              empiricalDistributionProbability_eq_multinomialMass_prod_singleton
                (μ := μ) (ν := ν) (x := x) hx
    _ = (Nat.multinomial Finset.univ
          (fun i : Fin (Fintype.card S) ↦
            empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) *
          (ENNReal.ofReal
              (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal)) *
            ∏ a : S, ((ν : Measure S) {a}) ^ empiricalCount n x a) := by
            refine congrArg (fun t : ENNReal ↦
              (Nat.multinomial Finset.univ
                (fun i : Fin (Fintype.card S) ↦
                  empiricalCount n x ((Fintype.equivFin S).symm i)) : ENNReal) * t) ?_
            simpa using
              (singletonMassProduct_eq_expNegKlFactor
                (μ := μ) (ν := ν) (n := n) (c := fun a : S ↦ empiricalCount n x a)
                hn hcount h_ac).symm
    _ = ENNReal.ofReal
          (Real.exp (-(n : ℝ) * (klDiv (ν : Measure S) (μ : Measure S)).toReal)) *
          empiricalDistributionProbability ν n ν := by
            rw [empiricalDistributionProbability_eq_multinomialMass_prod_singleton
              (μ := ν) (ν := ν) (x := x) hx]
            ac_rfl
    _ = empiricalDistributionProbability ν n ν *
          EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
            rw [mul_comm,
              ennrealExp_eq_erealExp_negNatMulKlDiv (μ := μ) (ν := ν) (n := n) hkl_ne_top]

-- The multinomial coefficient counts the words with empirical law `ν`. Comparing the
-- product weights under `μ` and `ν` gives the factor `exp (-n H(ν | μ))`. Under the
-- self-law `ν`, the histogram has probability between the polynomial prefactor and one.
/-- For every `n` and every empirical distribution `ν ∈ E_n`, the probability that an
i.i.d. sample with one-letter law `μ` has empirical distribution `ν` is bounded below by
`(n + 1)^{-#S} exp (-n H(ν | μ))` and above by `exp (-n H(ν | μ))`, where the relative entropy is
the canonical Kullback-Leibler divergence `klDiv (ν : Measure S) (μ : Measure S)`. -/
theorem empiricalDistributionProbability_bounds
    [Fintype S] [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) (n : ℕ) (ν : ProbabilityMeasure S)
    (hν : ν ∈ empiricalDistributions n) :
    empiricalLowerPrefactor S n *
        EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) ≤
      empiricalDistributionProbability μ n ν ∧
      empiricalDistributionProbability μ n ν ≤
        EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
  classical
  obtain ⟨x, hx⟩ := hν
  by_cases h_ac : (ν : Measure S) ≪ (μ : Measure S)
  · have hratio :=
        empiricalDistributionProbability_eq_selfProbability_mul_expNegKl
          (μ := μ) (ν := ν) (x := x) hx h_ac
    have hselfLower :
        empiricalLowerPrefactor S n ≤ empiricalDistributionProbability ν n ν :=
      empiricalDistributionProbability_self_ge_lowerPrefactor (S := S) (x := x) hx
    have hselfUpper : empiricalDistributionProbability ν n ν ≤ 1 := by
      rw [empiricalDistributionProbability_def]
      calc
        (((ProbabilityMeasure.pi fun _ : Fin n ↦ ν : ProbabilityMeasure (Fin n → S)) :
            Measure (Fin n → S)) (empiricalDistributionEvent n ν))
          ≤ (((ProbabilityMeasure.pi fun _ : Fin n ↦ ν : ProbabilityMeasure (Fin n → S)) :
              Measure (Fin n → S)) Set.univ) := by
                exact measure_mono (by intro y hy; simp)
        _ = 1 := by simp
    constructor
    · calc
        empiricalLowerPrefactor S n *
            EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal)))
          ≤ empiricalDistributionProbability ν n ν *
              EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
                exact mul_le_mul_left hselfLower _
        _ = empiricalDistributionProbability μ n ν := by
              simpa [mul_comm] using hratio.symm
    · calc
        empiricalDistributionProbability μ n ν
          = empiricalDistributionProbability ν n ν *
              EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
                simpa [mul_comm] using hratio
        _ ≤ 1 *
              EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
                exact mul_le_mul_left hselfUpper _
        _ = EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
              simp
  · have hprob_zero :
        empiricalDistributionProbability μ n ν = 0 :=
      empiricalDistributionProbability_eq_zero_of_not_absolutelyContinuous (μ := μ) hx h_ac
    obtain ⟨hn, _⟩ := mem_empiricalDistributionEvent_iff.mp hx
    have hkl_top : klDiv (ν : Measure S) (μ : Measure S) = ⊤ :=
      klDiv_of_not_ac h_ac
    have hMulTop : (n : EReal) * (⊤ : EReal) = ⊤ := by
      have hnpos : (0 : EReal) < (n : EReal) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      exact EReal.mul_top_of_pos hnpos
    have hExpZero :
        EReal.exp (-((n : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) = 0 := by
      rw [hkl_top, EReal.coe_ennreal_top, hMulTop, EReal.neg_top, EReal.exp_bot]
    constructor
    · simpa [hprob_zero, hExpZero]
    · simpa [hprob_zero, hExpZero]

end ProbabilityTheory
