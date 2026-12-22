/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.GaltonWatson
public import ReasLib.Probability.Martingale.Branching
public import ReasLib.Probability.Moments.Log
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.GeneratingFunction
public import Mathlib.Data.List.TFAE
import ReasLib.Probability.Process.Branching.Offspring
import ReasLib.Probability.Process.Branching.GeneratingFunction
import ReasLib.Probability.Process.Branching.Extinction
import ReasLib.Probability.Process.Wald
import ReasLib.Probability.Martingale.Convergence
import ReasLib.MeasureTheory.Function.UniformIntegrable
import ReasLib.MeasureTheory.Function.L2
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# The normalized Galton–Watson population

With positive offspring variance, dividing the population in generation
`n` by the `n`th power of the offspring mean gives a martingale for the
natural filtration. It converges almost surely to its canonical limit.
In the supercritical case the martingale is bounded in `L²` and the limit
has expectation one. In the critical and subcritical cases extinction
gives a limit of zero almost surely.

Under the positive variance and supercriticality hypotheses, expectation
one, positive expectation, and finiteness of the offspring `x log⁺ x`
moment are equivalent.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open Filter MeasureTheory
open MeasureTheory.Filtration
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (Z : ℕ → Ω → ℕ) (p : PMF ℕ)
variable (hZ_sm : ∀ n, StronglyMeasurable (Z n))

/-- Positive offspring variance forces the offspring mean to be
strictly positive and gives `L²` integrability for the casted identity under `p.toMeasure`. -/
private lemma offspringMeanPos_memLpTwo_of_variancePos
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    0 < (galtonWatsonOffspringMean p).toReal ∧ MemLp (fun k : ℕ ↦ (k : ℝ)) 2 p.toMeasure := by
  let m := (galtonWatsonOffspringMean p).toReal
  have hmem :
      MemLp (fun k : ℕ ↦ (k : ℝ)) 2 p.toMeasure := by
    refine ProbabilityTheory.memLp_two_of_variance_ne_zero
      MeasurableEmbedding.natCast.measurable.aestronglyMeasurable ?_
    exact ne_of_gt hvar_pos
  have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
  have hm_pos : 0 < m := by
    by_contra hm_not_pos
    have hm_zero : m = 0 := le_antisymm (not_lt.mp hm_not_pos) hm_nonneg
    have hid_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure :=
      hmem.integrable one_le_two
    have hnonneg : 0 ≤ᵐ[p.toMeasure] fun k : ℕ ↦ (k : ℝ) :=
      Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k
    have hint_zero : ∫ k, (k : ℝ) ∂p.toMeasure = 0 := by
      calc
        ∫ k, (k : ℝ) ∂p.toMeasure = ∑' k : ℕ, (p k).toReal * (k : ℝ) := by
          simpa [smul_eq_mul] using PMF.integral_eq_tsum p (fun k : ℕ ↦ (k : ℝ)) hid_int
        _ = ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
          refine tsum_congr fun k ↦ ?_
          ring
        _ = ∑' k : ℕ, (((k : ENNReal) * p k).toReal) := by
          refine tsum_congr fun k ↦ ?_
          simp [ENNReal.toReal_mul]
        _ = (∑' k : ℕ, (k : ENNReal) * p k).toReal := by
          symm
          rw [ENNReal.tsum_toReal_eq]
          intro k
          exact ENNReal.mul_ne_top (by simp) (p.apply_ne_top k)
        _ = m := by
          change ENNReal.toReal (galtonWatsonOffspringMean p) = ENNReal.toReal (galtonWatsonOffspringMean p)
          simp [galtonWatsonOffspringMean_eq_tsum]
        _ = 0 := hm_zero
    have hae_zero : (fun k : ℕ ↦ (k : ℝ)) =ᵐ[p.toMeasure] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hid_int).1 hint_zero
    have hvar_zero : Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure] = 0 := by
      rw [ProbabilityTheory.variance_congr hae_zero]
      simp
    exact (ne_of_gt hvar_pos) hvar_zero
  exact ⟨hm_pos, hmem⟩

/-- Strictly positive offspring variance gives square integrability of the offspring count
and hence a finite `x log⁺ x` moment. -/
private lemma hasFiniteXLogXMoment_of_variancePos
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    p.HasFiniteXLogXMoment :=
  PMF.HasFiniteXLogXMoment.of_memLpTwo
    (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).2

/-- A positive real offspring mean rules out an infinite
`galtonWatsonOffspringMean p`. -/
private lemma offspringMean_ne_top_of_pos
    (hm : 0 < (galtonWatsonOffspringMean p).toReal) :
    galtonWatsonOffspringMean p ≠ ⊤ := by
  let m := (galtonWatsonOffspringMean p).toReal
  intro htop
  have hm_zero : m = 0 := by
    change ENNReal.toReal (galtonWatsonOffspringMean p) = 0
    simp [htop]
  linarith

/-- The defining real offspring-moment series sums to the real offspring
mean `m`. -/
private lemma galtonWatsonOffspringMean_eq_tsumReal
    :
    ∑' k : ℕ, (k : ℝ) * (p k).toReal = (galtonWatsonOffspringMean p).toReal := by
  let m := (galtonWatsonOffspringMean p).toReal
  calc
    ∑' k : ℕ, (k : ℝ) * (p k).toReal = ∑' k : ℕ, (((k : ENNReal) * p k).toReal) := by
      refine tsum_congr fun k ↦ ?_
      simp [ENNReal.toReal_mul]
    _ = (∑' k : ℕ, (k : ENNReal) * p k).toReal := by
      symm
      rw [ENNReal.tsum_toReal_eq]
      intro k
      exact ENNReal.mul_ne_top (by simp) (p.apply_ne_top k)
    _ = m := by
      change ENNReal.toReal (galtonWatsonOffspringMean p) = ENNReal.toReal (galtonWatsonOffspringMean p)
      simp [galtonWatsonOffspringMean_eq_tsum]

/-- Positive offspring variance implies integrability of the casted
offspring identity under the offspring law. -/
private lemma galtonWatsonOffspringIdIntegrableReal_ofVariancePos
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure := by
  -- Proof comment: the `L²` control extracted from the positive-variance hypothesis implies
  -- the needed `L¹` integrability.
  exact (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).2.integrable one_le_two

omit [IsProbabilityMeasure μ] in
/-- Every offspring variable is integrable after casting from `ℕ` to
`ℝ`. -/
private lemma galtonWatsonOffspringIntegrableReal_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n i : ℕ) :
    Integrable (fun ω ↦ (offspring n i ω : ℝ)) μ := by
  have hIdentNat : IdentDistrib (offspring n i) id μ p.toMeasure :=
    (hoffspring_law n i).identDistrib ProbabilityTheory.HasLaw.id
  have hIdentReal :
      IdentDistrib (fun ω ↦ (offspring n i ω : ℝ)) (fun k : ℕ ↦ (k : ℝ)) μ p.toMeasure :=
    -- Proof comment: transport the common offspring law through the measurable embedding `ℕ ↪ ℝ`.
    hIdentNat.comp MeasurableEmbedding.natCast.measurable
  -- Proof comment: identical distribution transfers the discrete `L¹` bound to each realized
  -- offspring variable.
  exact (hIdentReal.integrable_iff).2 <|
    galtonWatsonOffspringIdIntegrableReal_ofVariancePos (p := p) hvar_pos

/-- The sigma-algebra generated by the whole offspring row at
generation `n`. -/
@[reducible] private def offspringRowSpace
    (offspring : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ ij ∈ {ij : ℕ × ℕ | ij.1 = n},
    MeasurableSpace.comap (fun ω ↦ offspring ij.1 ij.2 ω) Nat.instMeasurableSpace

omit [IsProbabilityMeasure μ] in
/-- The natural filtration of `Z` is contained in the sigma-algebra
generated by offspring rows strictly before the current generation. -/
private lemma galtonWatsonNaturalFiltration_le_offspringPast
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω)) :
    ∀ n, (Filtration.natural Z hZ_sm) n ≤ offspringPast (Ω := Ω) offspring n := by
  intro n
  -- Proof comment: each generator `Z k` of the natural filtration with `k ≤ n` is measurable
  -- with respect to the offspring rows that have already appeared by generation `n`.
  rw [Filtration.natural]
  refine iSup_le ?_
  intro k
  refine iSup_le ?_
  intro hkn
  have hbranch : Z k = branchingProcess 1 offspring k :=
    funext (eq_branchingProcess_of_recursion Z offspring hZ.initial hsucc k)
  rw [hbranch]
  exact (branchingProcess_measurable_offspringPast 1 offspring hkn).comap_le

omit [IsProbabilityMeasure μ] in
/-- The common offspring witness yields independence of the coordinate
comap sigma-algebras. -/
private lemma galtonWatsonOffspringComap_iIndep
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ) :
    iIndep
      (fun ij : ℕ × ℕ ↦
        MeasurableSpace.comap (fun ω ↦ offspring ij.1 ij.2 ω) Nat.instMeasurableSpace) μ := by
  -- Proof comment: `iIndepFun` is exactly independence of the coordinate comap sigma-algebras.
  simpa using hoffspring_indep.iIndep

omit [IsProbabilityMeasure μ] in
/-- A fresh offspring coordinate is independent of the population’s natural filtration
through the current generation. -/
private lemma galtonWatsonOffspring_indep_natural
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_meas : ∀ n i, Measurable (offspring n i))
    (n i : ℕ) :
    Indep (MeasurableSpace.comap (offspring n i) Nat.instMeasurableSpace)
      ((Filtration.natural Z hZ_sm) n) μ := by
  let mOff : ℕ × ℕ → MeasurableSpace Ω := fun ij ↦
    MeasurableSpace.comap (fun ω ↦ offspring ij.1 ij.2 ω) Nat.instMeasurableSpace
  have hPastIndep :
      Indep (mOff (n, i)) (offspringPast (Ω := Ω) offspring n) μ := by
    have hDisjoint :
        Disjoint ({(n, i)} : Set (ℕ × ℕ)) {ij : ℕ × ℕ | ij.1 < n} := by
      refine Set.disjoint_left.2 ?_
      intro ij hij hlt
      have hij' : ij = (n, i) := by simpa using hij
      have : n < n := by simp [hij'] at hlt
      exact lt_irrefl _ this
    -- Proof comment: the fresh coordinate `(n,i)` is disjoint from the sigma-algebra generated
    -- by all earlier offspring rows, so `indep_iSup_of_disjoint` applies directly.
    simpa [mOff, offspringPast] using
      (@ProbabilityTheory.indep_iSup_of_disjoint Ω (ℕ × ℕ) mOff _ μ
        (fun ij ↦ (hoffspring_meas ij.1 ij.2).comap_le)
        (galtonWatsonOffspringComap_iIndep (μ := μ) hoffspring_indep)
        {(n, i)} {ij : ℕ × ℕ | ij.1 < n} hDisjoint)
  -- Proof comment: descend from the larger offspring-past sigma-algebra to the natural filtration.
  simpa [mOff] using
    (ProbabilityTheory.indep_of_indep_of_le_right hPastIndep <|
      galtonWatsonNaturalFiltration_le_offspringPast
        (Z := Z) (p := p) hZ_sm (offspring := offspring) hZ hsucc n)

omit [IsProbabilityMeasure μ] in
/-- Each real-cast offspring coordinate has expectation equal to the
offspring mean `m`. -/
private lemma galtonWatsonOffspringIntegralReal_eq_mean_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n i : ℕ) :
    ∫ ω, (offspring n i ω : ℝ) ∂μ = (galtonWatsonOffspringMean p).toReal := by
  let m := (galtonWatsonOffspringMean p).toReal
  -- Proof comment: transport the discrete first moment of the offspring law through the common
  -- law of each offspring coordinate.
  calc
    ∫ ω, (offspring n i ω : ℝ) ∂μ = ∫ k, (k : ℝ) ∂p.toMeasure := by
      simpa [Function.comp] using
        (hoffspring_law n i).integral_comp
          MeasurableEmbedding.natCast.measurable.aestronglyMeasurable
    _ = ∑' k : ℕ, (p k).toReal * (k : ℝ) := by
      simpa [smul_eq_mul] using
        (PMF.integral_eq_tsum p (fun k : ℕ ↦ (k : ℝ))
          (galtonWatsonOffspringIdIntegrableReal_ofVariancePos (p := p) hvar_pos))
    _ = ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
      refine tsum_congr ?_
      intro k
      ring
    _ = m := by
      exact galtonWatsonOffspringMean_eq_tsumReal (p := p)

/-- Conditioning a single fresh offspring variable on the current
natural filtration returns the offspring mean. -/
private lemma galtonWatsonOffspring_condExp_real_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_meas : ∀ n i, Measurable (offspring n i))
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n i : ℕ) :
    μ[(fun ω ↦ (offspring n i ω : ℝ)) | (Filtration.natural Z hZ_sm) n] =ᵐ[μ]
      fun _ ↦ (galtonWatsonOffspringMean p).toReal := by
  let ℱZ := Filtration.natural Z hZ_sm
  -- Apply `condExp_indep_eq` over the sigma-algebra generated by the natural-valued process and
  -- use the cast only as the measurable observable on that sigma-algebra.
  have hcast_sm :
      StronglyMeasurable[MeasurableSpace.comap (offspring n i) Nat.instMeasurableSpace]
        (fun ω ↦ (offspring n i ω : ℝ)) := by
    -- Proof comment: the real-valued coordinate is a measurable transform of the nat-valued
    -- coordinate that generates the left sigma-algebra.
    exact Measurable.stronglyMeasurable <|
      MeasurableEmbedding.natCast.measurable.comp (comap_measurable (offspring n i))
  have hcond :
      μ[(fun ω ↦ (offspring n i ω : ℝ)) | ℱZ n] =ᵐ[μ]
        fun _ ↦ ∫ ω, (offspring n i ω : ℝ) ∂μ := by
    exact MeasureTheory.condExp_indep_eq
      ((hoffspring_meas n i).comap_le)
      (Filtration.le _ _)
      hcast_sm
      (galtonWatsonOffspring_indep_natural
        (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
        hZ hsucc hoffspring_indep hoffspring_meas n i)
  -- Proof comment: replace the deterministic conditional expectation by the common offspring mean.
  exact hcond.trans <| Filter.Eventually.of_forall fun _ ↦
    galtonWatsonOffspringIntegralReal_eq_mean_ofVariancePos
      (p := p) (offspring := offspring) hoffspring_law hvar_pos n i

/-- For a fixed prefix length, the conditional expectation of the fresh
offspring-row sum is the deterministic prefix length times the offspring mean. -/
private lemma galtonWatsonGenerationCondExpFixedPrefixReal_ofMeasurable_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_meas : ∀ n i, Measurable (offspring n i))
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n r : ℕ) :
    μ[(fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))) |
      (Filtration.natural Z hZ_sm) n] =ᵐ[μ]
      fun _ ↦ (r : ℝ) * (galtonWatsonOffspringMean p).toReal := by
  let m := (galtonWatsonOffspringMean p).toReal
  let ℱZ := Filtration.natural Z hZ_sm
  -- Apply the finite-sum conditional-expectation theorem after exposing
  -- coordinate measurability, instead of rebuilding the sum induction directly.
  let prefixRow : Ω → ℝ :=
    fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))
  have hsum :
      prefixRow =
        Finset.sum (Finset.range r) (fun i ↦ fun ω ↦ (offspring n i ω : ℝ)) := by
    funext ω
    simp [prefixRow, Finset.sum_apply]
  have hcond_sum :
      μ[prefixRow | ℱZ n] =ᵐ[μ]
        Finset.sum (Finset.range r)
          (fun i ↦ μ[(fun ω ↦ (offspring n i ω : ℝ)) | ℱZ n]) := by
    exact
      (condExp_congr_ae (Filter.EventuallyEq.of_eq hsum)).trans <|
        MeasureTheory.condExp_finsetSum (μ := μ) (s := Finset.range r)
          (f := fun i ω ↦ (offspring n i ω : ℝ))
          (fun i _ ↦
            galtonWatsonOffspringIntegrableReal_ofVariancePos
              (p := p) (μ := μ) (offspring := offspring) hoffspring_law hvar_pos n i)
          (ℱZ n)
  calc
    μ[(fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))) | ℱZ n]
        =ᵐ[μ] μ[prefixRow | ℱZ n] := by
          exact condExp_congr_ae <| Filter.EventuallyEq.of_eq <| by
            funext ω
            simp [prefixRow]
    _ =ᵐ[μ]
          Finset.sum (Finset.range r)
            (fun i ↦ μ[(fun ω ↦ (offspring n i ω : ℝ)) | ℱZ n]) := by
          exact hcond_sum
    _ =ᵐ[μ] Finset.sum (Finset.range r) (fun _ ↦ fun _ ↦ m) := by
          exact eventuallyEq_sum fun i _ ↦
            galtonWatsonOffspring_condExp_real_ofVariancePos
              (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
              hZ hsucc hoffspring_indep hoffspring_meas hoffspring_law hvar_pos n i
    _ =ᵐ[μ] fun _ ↦ (r : ℝ) * m := by
          exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- On each generation slice `{Z n = r}`, the next-generation integral
agrees with the integral of the mean offspring count times the current population. -/
private lemma generationSliceIntegral_eq_meanMul_of_measurable
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_meas : ∀ n i, Measurable (offspring n i))
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[(Filtration.natural Z hZ_sm) n] s) (r : ℕ) :
    ∫ ω in s ∩ {ω | Z n ω = r}, (Z (n + 1) ω : ℝ) ∂μ
      = ∫ ω in s ∩ {ω | Z n ω = r}, (galtonWatsonOffspringMean p).toReal * (Z n ω : ℝ) ∂μ := by
  let m := (galtonWatsonOffspringMean p).toReal
  let ℱZ := Filtration.natural Z hZ_sm
  have hslice :
      MeasurableSet[ℱZ n] ((Z n) ⁻¹' {r}) :=
    (Filtration.stronglyAdapted_natural hZ_sm n).measurable (measurableSet_singleton r)
  have hA_rel : MeasurableSet[ℱZ n] (s ∩ {ω | Z n ω = r}) := by
    simpa [Set.preimage] using hs.inter hslice
  have hA : MeasurableSet (s ∩ {ω | Z n ω = r}) :=
    Filtration.le _ _ _ hA_rel
  have hprefix_int :
      Integrable (fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))) μ := by
    -- Proof comment: the deterministic prefix is a finite sum of integrable offspring variables.
    simpa using
      (integrable_finsetSum (Finset.range r) fun i _ ↦
        galtonWatsonOffspringIntegrableReal_ofVariancePos
          (p := p) (μ := μ) (offspring := offspring) hoffspring_law hvar_pos n i)
  have hprefix_condExp :
      μ[(fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))) | ℱZ n] =ᵐ[μ]
        fun _ ↦ (r : ℝ) * m := by
    simpa using
      galtonWatsonGenerationCondExpFixedPrefixReal_ofMeasurable_ofVariancePos
        (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
        hZ hsucc hoffspring_indep hoffspring_meas hoffspring_law hvar_pos n r
  calc
    ∫ ω in s ∩ {ω | Z n ω = r}, (Z (n + 1) ω : ℝ) ∂μ
        =
          ∫ ω in s ∩ {ω | Z n ω = r},
            Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ)) ∂μ := by
              -- Proof comment: on the fiber `{Z n = r}`, the next generation collapses to the
              -- deterministic prefix sum of that length.
              refine setIntegral_congr_ae hA ?_
              exact Filter.Eventually.of_forall fun ω hω ↦ by
                rcases hω with ⟨_, hz⟩
                have hz' : Z n ω = r := by simpa using hz
                simp [hsucc n ω, hz']
    _ =
          ∫ ω in s ∩ {ω | Z n ω = r},
            μ[(fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))) | ℱZ n] ω ∂μ := by
              symm
              exact setIntegral_condExp (Filtration.le _ _) hprefix_int hA_rel
    _ = ∫ ω in s ∩ {ω | Z n ω = r}, (r : ℝ) * m ∂μ := by
          -- Proof comment: the fixed-prefix conditional expectation is the constant
          -- `(r : ℝ) * m` on the entire slice.
          refine setIntegral_congr_ae hA ?_
          exact hprefix_condExp.mono fun ω hω _ ↦ hω
    _ = ∫ ω in s ∩ {ω | Z n ω = r}, m * (Z n ω : ℝ) ∂μ := by
          -- Proof comment: the right-hand side is also constant on the same fiber.
          symm
          refine setIntegral_congr_ae hA ?_
          exact Filter.Eventually.of_forall fun ω hω ↦ by
            rcases hω with ⟨_, hz⟩
            have hz' : Z n ω = r := by simpa using hz
            simp [hz', mul_comm]

/-- On each generation slice `{Z n = r}`, the next-generation integral
agrees with the integral of the mean offspring count times the current population. -/
private lemma galtonWatsonGenerationSliceIntegral_eq_meanMul_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[(Filtration.natural Z hZ_sm) n] s) (r : ℕ) :
    ∫ ω in s ∩ {ω | Z n ω = r}, (Z (n + 1) ω : ℝ) ∂μ
      = ∫ ω in s ∩ {ω | Z n ω = r}, (galtonWatsonOffspringMean p).toReal * (Z n ω : ℝ) ∂μ := by
  rcases exists_measurable_offspring_modification μ Z p
      (fun n ↦ (hZ_sm n).measurable) hsucc hoffspring_indep hoffspring_law with
    ⟨offspringMeas, hoffspringMeas_meas, hsucc_meas, hoffspringMeas_indep,
      hoffspringMeas_law, _hagree⟩
  exact generationSliceIntegral_eq_meanMul_of_measurable
    (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspringMeas)
    hZ hsucc_meas hoffspringMeas_indep hoffspringMeas_meas hoffspringMeas_law hvar_pos n hs r

/-- The real cast of the current generation is relatively measurable
for the natural filtration at time `n`. -/
private lemma galtonWatsonGenerationReal_measurable_natural
    (n : ℕ) :
    Measurable[(Filtration.natural Z hZ_sm) n] (fun ω ↦ (Z n ω : ℝ)) := by
  -- Proof comment: compose the natural-filtration measurability of `Z n` with the measurable
  -- embedding `ℕ ↪ ℝ`.
  exact MeasurableEmbedding.natCast.measurable.comp
    (Filtration.stronglyAdapted_natural hZ_sm n).measurable

omit [IsProbabilityMeasure μ] in
/-- An integrable set integral can be decomposed over the fibers of a
measurable `ℕ`-valued map. -/
private lemma galtonWatsonSetIntegral_eq_tsum_fibers
    {T : Ω → ℕ} (hT : Measurable T) {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω in s, f ω ∂μ = ∑' r : ℕ, ∫ ω in s ∩ {ω | T ω = r}, f ω ∂μ := by
  let A : ℕ → Set Ω := fun r ↦ s ∩ {ω | T ω = r}
  have hA_meas : ∀ r : ℕ, MeasurableSet (A r) := by
    intro r
    exact hs.inter (hT (measurableSet_singleton r))
  have hA_disjoint : Pairwise (fun r r' ↦ Disjoint (A r) (A r')) := by
    intro r r' hrr'
    refine Set.disjoint_left.2 ?_
    intro ω hω hω'
    have hr : T ω = r := hω.2
    have hr' : T ω = r' := hω'.2
    exact hrr' (hr.symm.trans hr')
  have hA_cover : s = ⋃ r : ℕ, A r := by
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion.2 ⟨T ω, ?_⟩
      simp [A, hω]
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨r, hr⟩
      exact hr.1
  have hf_on_union : IntegrableOn f (⋃ r : ℕ, A r) μ := by
    simpa [hA_cover] using hf.integrableOn
  -- Proof comment: the fibers `s ∩ {T = r}` form a measurable disjoint partition of `s`, so the
  -- set integral is the countable sum of the fiberwise integrals.
  calc
    ∫ ω in s, f ω ∂μ = ∫ ω in ⋃ r : ℕ, A r, f ω ∂μ := by rw [hA_cover]
    _ = ∑' r : ℕ, ∫ ω in A r, f ω ∂μ := by
      rw [integral_iUnion hA_meas hA_disjoint hf_on_union]
    _ = ∑' r : ℕ, ∫ ω in s ∩ {ω | T ω = r}, f ω ∂μ := by rfl

omit [IsProbabilityMeasure μ] in
/-- On a fiber `{Z n = r}`, the next generation equals a fixed
offspring-row prefix and is therefore integrable. -/
private lemma galtonWatsonGenerationIntegrableOnFiber_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ_sm : ∀ n, StronglyMeasurable (Z n))
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n r : ℕ) :
    IntegrableOn (fun ω ↦ (Z (n + 1) ω : ℝ)) {ω | Z n ω = r} μ := by
  let prefixRow : Ω → ℝ :=
    fun ω ↦ Finset.sum (Finset.range r) (fun i ↦ (offspring n i ω : ℝ))
  have hprefix_int : Integrable prefixRow μ := by
    -- Proof comment: the fixed prefix is a finite sum of integrable offspring coordinates.
    simpa [prefixRow] using
      (integrable_finsetSum (Finset.range r) fun i _ ↦
        galtonWatsonOffspringIntegrableReal_ofVariancePos
          (p := p) (μ := μ) (offspring := offspring) hoffspring_law hvar_pos n i)
  have hfiber_meas : MeasurableSet {ω | Z n ω = r} := by
    exact (hZ_sm n).measurable (measurableSet_singleton r)
  refine (hprefix_int.integrableOn).congr_fun ?_ hfiber_meas
  intro ω hω
  have hz : Z n ω = r := by simpa using hω
  simp [prefixRow, hsucc n ω, hz]

/-- Each generation size is integrable after casting from `ℕ` to `ℝ`.
-/
private lemma galtonWatsonGenerationIntegrableReal_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ_sm : ∀ n, StronglyMeasurable (Z n))
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    ∀ n, Integrable (fun ω ↦ (Z n ω : ℝ)) μ := by
  let m := (galtonWatsonOffspringMean p).toReal
  intro n
  induction n with
  | zero =>
      -- Proof comment: a Galton--Watson process starts from one ancestor, so `Z₀ = 1`.
      simp [IsGaltonWatsonProcess.initial hZ]
  | succ n ih =>
      let f : Ω → ℝ := fun ω ↦ (Z (n + 1) ω : ℝ)
      let g : Ω → ℝ := fun ω ↦ m * (Z n ω : ℝ)
      let A : ℕ → Set Ω := fun r ↦ {ω | Z n ω = r}
      have hm0 : 0 < m := (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).1
      have hg_int : Integrable g μ := by
        -- Proof comment: the induction hypothesis transfers integrability to the mean-scaled
        -- current generation.
        simpa [g] using ih.const_mul m
      have hf_nonneg : 0 ≤ᵐ[μ] f := by
        -- Proof comment: generation sizes are nonnegative after casting to `ℝ`.
        filter_upwards with ω
        exact Nat.cast_nonneg (Z (n + 1) ω)
      have hg_nonneg : 0 ≤ᵐ[μ] g := by
        -- Proof comment: the offspring mean is positive and `Z n` is nonnegative.
        filter_upwards with ω
        exact mul_nonneg hm0.le (Nat.cast_nonneg (Z n ω))
      have hf_aesm : AEStronglyMeasurable f μ := by
        -- Proof comment: `Z (n + 1)` is strongly measurable and the cast `ℕ → ℝ` is measurable.
        change AEStronglyMeasurable ((Nat.cast : ℕ → ℝ) ∘ Z (n + 1)) μ
        exact (MeasurableEmbedding.natCast.measurable.comp
          (hZ_sm (n + 1)).measurable).aestronglyMeasurable
      have hA_meas : ∀ r : ℕ, MeasurableSet (A r) := by
        intro r
        exact (hZ_sm n).measurable (measurableSet_singleton r)
      have hA_disjoint : Pairwise (fun r r' ↦ Disjoint (A r) (A r')) := by
        intro r r' hrr'
        refine Set.disjoint_left.2 ?_
        intro ω hω hω'
        exact hrr' (hω.symm.trans hω')
      have hA_union : Set.univ = ⋃ r : ℕ, A r := by
        ext ω
        simp [A]
      have hfiber_lintegral :
          ∀ r : ℕ,
            ∫⁻ ω in A r, ENNReal.ofReal (f ω) ∂μ =
              ∫⁻ ω in A r, ENNReal.ofReal (g ω) ∂μ := by
        intro r
        have hslice_int :
            ∫ ω in A r, f ω ∂μ = ∫ ω in A r, g ω ∂μ := by
          -- Proof comment: the slice identity is the only transport step from the offspring
          -- prefix computation to the generation-level integral.
          simpa [A, f, g] using
            galtonWatsonGenerationSliceIntegral_eq_meanMul_ofVariancePos
              (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
              hZ hsucc hoffspring_indep hoffspring_law hvar_pos n
              (s := Set.univ) (hs := by simp) r
        have hfiber_int : IntegrableOn f (A r) μ := by
          simpa [f, A] using
            galtonWatsonGenerationIntegrableOnFiber_ofVariancePos
              (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
              hsucc hoffspring_law hvar_pos n r
        have hgfiber_int : IntegrableOn g (A r) μ := hg_int.integrableOn
        have hfiber_nonneg : 0 ≤ᵐ[μ.restrict (A r)] f := by
          filter_upwards with ω
          exact Nat.cast_nonneg (Z (n + 1) ω)
        have hgfiber_nonneg : 0 ≤ᵐ[μ.restrict (A r)] g := by
          filter_upwards with ω
          exact mul_nonneg hm0.le (Nat.cast_nonneg (Z n ω))
        have hleft :
            ENNReal.ofReal (∫ ω in A r, f ω ∂μ) =
              ∫⁻ ω in A r, ENNReal.ofReal (f ω) ∂μ := by
          simpa [A, f] using
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (μ := μ.restrict (A r)) hfiber_int hfiber_nonneg)
        have hright :
            ENNReal.ofReal (∫ ω in A r, g ω ∂μ) =
              ∫⁻ ω in A r, ENNReal.ofReal (g ω) ∂μ := by
          simpa [A, g] using
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (μ := μ.restrict (A r)) hgfiber_int hgfiber_nonneg)
        calc
          ∫⁻ ω in A r, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal (∫ ω in A r, f ω ∂μ) := by
            exact hleft.symm
          _ = ENNReal.ofReal (∫ ω in A r, g ω ∂μ) := by rw [hslice_int]
          _ = ∫⁻ ω in A r, ENNReal.ofReal (g ω) ∂μ := hright
      have hlintegral_eq :
          ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
        -- Proof comment: sum the fiberwise lower-integral identities over the measurable
        -- partition `{Z n = r}`.
        calc
          ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ ω in Set.univ, ENNReal.ofReal (f ω) ∂μ := by
            rw [Measure.restrict_univ]
          _ = ∫⁻ ω in ⋃ r : ℕ, A r, ENNReal.ofReal (f ω) ∂μ := by rw [hA_union]
          _ = ∑' r : ℕ, ∫⁻ ω in A r, ENNReal.ofReal (f ω) ∂μ := by
            exact lintegral_iUnion hA_meas hA_disjoint (fun ω ↦ ENNReal.ofReal (f ω))
          _ = ∑' r : ℕ, ∫⁻ ω in A r, ENNReal.ofReal (g ω) ∂μ := by
            exact tsum_congr hfiber_lintegral
          _ = ∫⁻ ω in ⋃ r : ℕ, A r, ENNReal.ofReal (g ω) ∂μ := by
            symm
            exact lintegral_iUnion hA_meas hA_disjoint (fun ω ↦ ENNReal.ofReal (g ω))
          _ = ∫⁻ ω in Set.univ, ENNReal.ofReal (g ω) ∂μ := by rw [hA_union]
          _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by rw [Measure.restrict_univ]
      have hg_lintegral_ne_top : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≠ ∞ := by
        have hright :
            ENNReal.ofReal (∫ ω, g ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
          simpa [g] using MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg
        rw [← hright]
        exact ENNReal.ofReal_ne_top
      refine (lintegral_ofReal_ne_top_iff_integrable hf_aesm hf_nonneg).1 ?_
      rw [hlintegral_eq]
      exact hg_lintegral_ne_top

/-- Conditioning the next generation on the current natural filtration
returns the offspring mean times the current generation size. -/
private lemma galtonWatsonGeneration_condExp_real_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n : ℕ) :
    μ[(fun ω ↦ (Z (n + 1) ω : ℝ)) | (Filtration.natural Z hZ_sm) n] =ᵐ[μ]
      fun ω ↦ (galtonWatsonOffspringMean p).toReal * (Z n ω : ℝ) := by
  let m := (galtonWatsonOffspringMean p).toReal
  let ℱZ := Filtration.natural Z hZ_sm
  let f : Ω → ℝ := fun ω ↦ (Z (n + 1) ω : ℝ)
  let g : Ω → ℝ := fun ω ↦ m * (Z n ω : ℝ)
  have hf_int : Integrable f μ :=
    galtonWatsonGenerationIntegrableReal_ofVariancePos
      (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
      hZ hsucc hoffspring_indep hoffspring_law hvar_pos (n + 1)
  have hg_int : Integrable g μ := by
    simpa [g] using
      (galtonWatsonGenerationIntegrableReal_ofVariancePos
        (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
        hZ hsucc hoffspring_indep hoffspring_law hvar_pos n).const_mul m
  have hZn_meas : Measurable (Z n) := (hZ_sm n).measurable
  have hZn_rel_meas : Measurable[ℱZ n] (fun ω ↦ (Z n ω : ℝ)) :=
    galtonWatsonGenerationReal_measurable_natural (Z := Z) (hZ_sm := hZ_sm) n
  have hg_meas : AEStronglyMeasurable[ℱZ n] g μ := by
    simpa [g] using (hZn_rel_meas.const_mul m).aestronglyMeasurable
  -- Decompose the test-set integrals by the population-size fibers, rather than
  -- reopening the slice decomposition inside the uniqueness proof.
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := μ) (f := f) (g := g)
    (hm := Filtration.le _ _) hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_meas).symm
  intro s hs hμs
  have hs_meas : MeasurableSet s := Filtration.le _ _ s hs
  calc
    ∫ ω in s, g ω ∂μ
        = ∑' r : ℕ, ∫ ω in s ∩ {ω | Z n ω = r}, g ω ∂μ := by
            simpa [g] using
              galtonWatsonSetIntegral_eq_tsum_fibers
                (μ := μ) (T := Z n) hZn_meas hs_meas (f := g) hg_int
    _ = ∑' r : ℕ, ∫ ω in s ∩ {ω | Z n ω = r}, f ω ∂μ := by
          refine tsum_congr fun r ↦ ?_
          simpa [f, g] using
            (galtonWatsonGenerationSliceIntegral_eq_meanMul_ofVariancePos
              (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
              hZ hsucc hoffspring_indep hoffspring_law hvar_pos n
              (s := s) (hs := hs) r).symm
    _ = ∫ ω in s, f ω ∂μ := by
          simpa [f] using
            (galtonWatsonSetIntegral_eq_tsum_fibers
              (μ := μ) (T := Z n) hZn_meas hs_meas (f := f) hf_int).symm

/-- The real-valued generation sizes are integrable, and the conditional mean of the next
generation is the current population times the offspring mean. -/
private lemma galtonWatsonGenerationRealOwner_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    (∀ n, Integrable (fun ω ↦ (Z n ω : ℝ)) μ) ∧
      (∀ n, μ[(fun ω ↦ (Z (n + 1) ω : ℝ)) | (Filtration.natural Z hZ_sm) n] =ᵐ[μ]
        fun ω ↦ (galtonWatsonOffspringMean p).toReal * (Z n ω : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro n
    exact galtonWatsonGenerationIntegrableReal_ofVariancePos
      (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
      hZ hsucc hoffspring_indep hoffspring_law hvar_pos n
  · intro n
    exact galtonWatsonGeneration_condExp_real_ofVariancePos
      (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
      hZ hsucc hoffspring_indep hoffspring_law hvar_pos n

/-- With strictly positive offspring variance, the population divided by the offspring mean
to the generation power is a martingale for the population’s natural filtration. -/
theorem IsGaltonWatsonProcess.normalized_martingale
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    Martingale
      (branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal)
      (Filtration.natural Z hZ_sm) μ := by
  let m := (galtonWatsonOffspringMean p).toReal
  let ℱZ := Filtration.natural Z hZ_sm
  let Zℝ : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω : ℝ)
  have hZℝ_sm : ∀ n, StronglyMeasurable (Zℝ n) := by
    intro n
    exact (MeasurableEmbedding.natCast.measurable.comp (hZ_sm n).measurable).stronglyMeasurable
  have hℱ_eq : Filtration.natural Zℝ hZℝ_sm = ℱZ := by
    have hNatCast :
        MeasurableSpace.comap (Nat.cast : ℕ → ℝ) Real.measurableSpace =
          Nat.instMeasurableSpace :=
      MeasurableEmbedding.natCast.comap_eq
    -- Proof comment: composing `Z` with the measurable embedding `ℕ ↪ ℝ` does not change the
    -- natural filtration.
    apply Filtration.ext
    funext n
    have hcomap :
        ∀ j, MeasurableSpace.comap (Zℝ j) Real.measurableSpace =
          MeasurableSpace.comap (Z j) Nat.instMeasurableSpace := by
      intro j
      calc
        MeasurableSpace.comap (Zℝ j) Real.measurableSpace
            = MeasurableSpace.comap ((Nat.cast : ℕ → ℝ) ∘ Z j) Real.measurableSpace := by
                rfl
        _ = MeasurableSpace.comap (Z j)
              (MeasurableSpace.comap (Nat.cast : ℕ → ℝ) Real.measurableSpace) := by
                rw [MeasurableSpace.comap_comp]
        _ = MeasurableSpace.comap (Z j) Nat.instMeasurableSpace := by
                rw [hNatCast]
    simp [ℱZ, Filtration.natural, hcomap]
  have hm_pos : 0 < m := (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).1
  rcases hZ.exists_offspring with ⟨offspring, hsucc, hoffspring_indep, hoffspring_law⟩
  have howner :
      (∀ n, Integrable (fun ω ↦ (Z n ω : ℝ)) μ) ∧
        (∀ n, μ[(fun ω ↦ (Z (n + 1) ω : ℝ)) | ℱZ n] =ᵐ[μ] fun ω ↦ m * (Z n ω : ℝ)) :=
    galtonWatsonGenerationRealOwner_ofVariancePos
      (Z := Z) (p := p) (hZ_sm := hZ_sm) (offspring := offspring)
      hZ hsucc hoffspring_indep hoffspring_law hvar_pos
  have hZ_int : ∀ n, Integrable (Zℝ n) μ := by
    intro n
    simpa [Zℝ] using howner.1 n
  have h_step :
      ∀ n, μ[Zℝ (n + 1) | (Filtration.natural Zℝ hZℝ_sm) n] =ᵐ[μ] fun ω ↦ m * Zℝ n ω := by
    intro n
    -- Proof comment: the branching-step conditional expectation is already proved for the
    -- nat-generated filtration.
    rw [hℱ_eq]
    simpa [Zℝ] using howner.2 n
  simpa [branchingNormalizedProcess, Zℝ, hℱ_eq] using
    branchingNormalizedProcess_martingale hm_pos hZℝ_sm hZ_int h_step

omit [MeasurableSpace Ω] in
/-- The normalized branching process is pointwise nonnegative. -/
private lemma branchingNormalizedProcess_nonneg
    (hm : 0 < (galtonWatsonOffspringMean p).toReal) :
    0 ≤ (branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal) := by
  let m := (galtonWatsonOffspringMean p).toReal
  intro n ω
  have hm_nonneg : 0 ≤ m := le_of_lt hm
  -- Proof comment: both the normalization factor `(m^n)⁻¹` and the population size are nonnegative.
  simpa [branchingNormalizedProcess] using
    mul_nonneg
      (inv_nonneg.mpr (pow_nonneg hm_nonneg n))
      (Nat.cast_nonneg (Z n ω))

omit [IsProbabilityMeasure μ] in
/-- The normalized process starts from the constant random variable
`1`. -/
private lemma branchingNormalizedProcess_zero_eq_one
    (hZ : IsGaltonWatsonProcess Z μ p) :
    branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ))
      (galtonWatsonOffspringMean p).toReal 0 = fun _ ↦ (1 : ℝ) := by
  -- Proof comment: the initial generation is one ancestor, and the time-zero normalization is trivial.
  funext ω
  simp [branchingNormalizedProcess, IsGaltonWatsonProcess.initial hZ ω]

/-- The normalized Galton--Watson process converges almost surely to
its canonical limit process. -/
private lemma branchingNormalizedProcess_ae_tendsto_limitProcess
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    let m := (galtonWatsonOffspringMean p).toReal
    let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
    let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 (Wlim ω)) := by
  let m := (galtonWatsonOffspringMean p).toReal
  let ℱZ := Filtration.natural Z hZ_sm
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  have hm_pos : 0 < m := (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).1
  have hW_mart :
      Martingale W ℱZ μ :=
    IsGaltonWatsonProcess.normalized_martingale (Z := Z) (p := p) hZ_sm hZ hvar_pos
  have hW_nonneg : 0 ≤ W :=
    branchingNormalizedProcess_nonneg (Z := Z) (p := p) hm_pos
  have hW0 : ∫ ω, W 0 ω ∂μ = (1 : ℝ) := by
    -- Proof comment: the normalized process starts from the constant random variable `1`.
    rw [show W 0 = fun _ ↦ (1 : ℝ) by
      exact branchingNormalizedProcess_zero_eq_one (Z := Z) (p := p) hZ]
    simp
  have hExpectationEq : ∀ n, ∫ ω, W n ω ∂μ = (1 : ℝ) := by
    intro n
    calc
      ∫ ω, W n ω ∂μ = ∫ ω, W 0 ω ∂μ := by
        simpa [setIntegral_univ] using
          (hW_mart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
      _ = 1 := hW0
  have hBound : ∀ n, eLpNorm (W n) 1 μ ≤ ENNReal.ofReal (1 : ℝ) := by
    intro n
    exact le_of_eq <| by
      calc
        eLpNorm (W n) 1 μ = ENNReal.ofReal (∫ ω, ‖W n ω‖ ∂μ) := by
          rw [eLpNorm_one_eq_lintegral_enorm (hW_mart.integrable n).aestronglyMeasurable]
          exact (ofReal_integral_norm_eq_lintegral_enorm (hW_mart.integrable n)).symm
        _ = ENNReal.ofReal (∫ ω, W n ω ∂μ) := by
          refine congrArg ENNReal.ofReal ?_
          refine integral_congr_ae ?_
          filter_upwards [Filter.Eventually.of_forall fun ω ↦ hW_nonneg n ω] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg hω]
        _ = ENNReal.ofReal 1 := by rw [hExpectationEq n]
  -- Proof comment: the constant `L¹` bound yields the standard almost-sure convergence to the
  -- canonical limit process.
  exact hW_mart.submartingale.ae_tendsto_limitProcess hBound

omit [IsProbabilityMeasure μ] in
/-- The fresh offspring row at generation `n` is independent of all
earlier offspring rows. -/
private lemma offspringRowSpace_indep_offspringPast
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hoffspring_meas : ∀ k i, Measurable (offspring k i))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (n : ℕ) :
    Indep (offspringRowSpace (Ω := Ω) offspring n)
      (offspringPast (Ω := Ω) offspring n) μ := by
  let mOff : ℕ × ℕ → MeasurableSpace Ω := fun ij ↦
    MeasurableSpace.comap (fun ω ↦ offspring ij.1 ij.2 ω) Nat.instMeasurableSpace
  have hDisjoint :
      Disjoint {ij : ℕ × ℕ | ij.1 = n} {ij : ℕ × ℕ | ij.1 < n} := by
    refine Set.disjoint_left.2 ?_
    intro ij hij hpast
    exact lt_irrefl n (hij ▸ hpast)
  -- Proof comment: the whole row at time `n` and the strict past use disjoint coordinates of the
  -- offspring array, so sigma-algebra independence comes from `indep_iSup_of_disjoint`.
  simpa [mOff, offspringRowSpace, offspringPast] using
    (@ProbabilityTheory.indep_iSup_of_disjoint Ω (ℕ × ℕ) mOff _ μ
      (fun ij ↦ (hoffspring_meas ij.1 ij.2).comap_le)
      (galtonWatsonOffspringComap_iIndep (μ := μ) hoffspring_indep)
      {ij : ℕ × ℕ | ij.1 = n} {ij : ℕ × ℕ | ij.1 < n} hDisjoint)

omit [MeasurableSpace Ω] in
/-- The full current offspring row is measurable with respect to the
sigma-algebra generated by that row. -/
private lemma rowSequence_comap_le_offspringRowSpace
    {offspring : ℕ → ℕ → Ω → ℕ} (n : ℕ) :
    MeasurableSpace.comap (fun ω ↦ fun i : ℕ ↦ offspring n i ω) inferInstance ≤
      offspringRowSpace (Ω := Ω) offspring n := by
  let _ : MeasurableSpace Ω := offspringRowSpace (Ω := Ω) offspring n
  have hrow_meas :
      Measurable (fun ω ↦ fun i : ℕ ↦ offspring n i ω) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_iff_comap_le.mpr <|
      le_iSup_of_le (n, i) <| le_iSup_of_le (by simp) le_rfl
  simpa using hrow_meas.comap_le

/-- The current generation size is independent of the fresh offspring
row used to build the next generation. -/
private lemma galtonWatsonGeneration_indep_offspringRow
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_meas : ∀ n i, Measurable (offspring n i))
    (n : ℕ) :
    IndepFun (Z n) (fun ω ↦ fun k : ℕ ↦ offspring n k ω) μ := by
  -- The row-generated sigma-algebra gives independence from the entire fresh row.
  have hbase :
      Indep (offspringRowSpace (Ω := Ω) offspring n)
        (offspringPast (Ω := Ω) offspring n) μ :=
    offspringRowSpace_indep_offspringPast (Ω := Ω) (μ := μ) (offspring := offspring)
      hoffspring_meas hoffspring_indep n
  have hgen :
      MeasurableSpace.comap (Z n) inferInstance ≤ offspringPast (Ω := Ω) offspring n := by
    have hbranch : Z n = branchingProcess 1 offspring n :=
      funext (eq_branchingProcess_of_recursion Z offspring hZ.initial hsucc n)
    rw [hbranch]
    exact (branchingProcess_measurable_offspringPast_self 1 offspring n).comap_le
  have hrow :
      MeasurableSpace.comap (fun ω ↦ fun k : ℕ ↦ offspring n k ω) inferInstance ≤
        offspringRowSpace (Ω := Ω) offspring n :=
    rowSequence_comap_le_offspringRowSpace (Ω := Ω) (offspring := offspring) n
  have hIndep :
      Indep (MeasurableSpace.comap (Z n) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ fun k : ℕ ↦ offspring n k ω) inferInstance) μ := by
    have hgen_row :
        Indep (MeasurableSpace.comap (Z n) inferInstance)
          (offspringRowSpace (Ω := Ω) offspring n) μ := by
      exact (ProbabilityTheory.indep_of_indep_of_le_right hbase hgen).symm
    -- Proof comment: `Z n` is measurable with respect to the strict past, while the row map is
    -- measurable with respect to the sigma-algebra generated by the fresh row.
    exact ProbabilityTheory.indep_of_indep_of_le_right hgen_row hrow
  exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).2 hIndep

/-- The probability that the `n`th generation is already extinct is the
standard extinction approximation `q_n`. -/
private lemma galtonWatsonGenerationZeroProb_eq_extinctionApproximation
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ_meas : ∀ n, StronglyMeasurable (Z n))
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ) :
    ∀ n, (μ {ω | Z n ω = 0}).toReal = galtonWatsonExtinctionApproximation p n := by
  intro n
  obtain ⟨Y, hY_meas, hrec, hY_indep, hY_law, _⟩ :=
    exists_measurable_offspring_modification μ Z p
      (fun k ↦ (hZ_meas k).measurable) hsucc hoffspring_indep hoffspring_law
  have hbranch : Z n = branchingProcess 1 Y n :=
    funext (eq_branchingProcess_of_recursion Z Y hZ.initial hrec n)
  let P : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hpgf := branchingProcessPgf_eq_iterate_pow P p 1 n Y hY_meas hY_indep hY_law z₀
  have hmeas := measurable_branchingProcess (x := 1) (Y := Y) hY_meas n
  have hzero :
      (probabilityGeneratingFunction (natLawPMF (P : Measure Ω) (branchingProcess 1 Y n)
        hmeas) z₀ : ℝ) = (μ {ω | Z n ω = 0}).toReal := by
    rw [probabilityGeneratingFunction_apply_zero, ← PMF.toMeasure_apply_singleton
      (natLawPMF (P : Measure Ω) (branchingProcess 1 Y n) hmeas) 0 (measurableSet_singleton 0),
      natLawPMF_toMeasure, Measure.map_apply hmeas (measurableSet_singleton 0), hbranch]; rfl
  rw [hzero] at hpgf
  simpa [galtonWatsonExtinctionApproximation, z₀] using hpgf

/-- Extinction probability `1` forces almost-sure extinction of the
Galton--Watson process at some finite generation. -/
private lemma galtonWatsonExtinctionAE_of_extinctionProbability_one
    (hZ_meas : ∀ n, StronglyMeasurable (Z n))
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hq : galtonWatsonExtinctionProbability p = 1) :
    ∀ᵐ ω ∂μ, ∃ n, Z n ω = 0 := by
  rcases hZ.exists_offspring with ⟨offspring, hsucc, hoffspring_indep, hoffspring_law⟩
  let A : ℕ → Set Ω := fun n ↦ {ω | Z n ω = 0}
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact (hZ_meas n).measurable (measurableSet_singleton 0)
  have hA_mono : Monotone A := by
    refine monotone_nat_of_le_succ ?_
    intro n ω hω
    -- Proof comment: once a generation is extinct, the next generation is the empty offspring
    -- sum and therefore also zero.
    calc
      Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω) := hsucc n ω
      _ = Finset.sum (Finset.range 0) (fun i ↦ offspring n i ω) := by rw [hω]
      _ = 0 := by simp
  have hApprox_tendsto_one :
      Tendsto (galtonWatsonExtinctionApproximation p) atTop (𝓝 (1 : ℝ)) := by
    rw [← hq]
    exact galtonWatsonExtinctionApproximation_tendsto p
  have hMeasure_tendsto_one :
      Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 (1 : ℝ)) := by
    refine Tendsto.congr' ?_ hApprox_tendsto_one
    exact Filter.Eventually.of_forall fun n ↦
      (galtonWatsonGenerationZeroProb_eq_extinctionApproximation
        (Z := Z) (p := p) (μ := μ) hZ_meas hZ hsucc hoffspring_indep hoffspring_law n).symm
  have hUnion_tendsto :
      Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 ((μ (⋃ n, A n)).toReal)) := by
    -- Proof comment: continuity from below identifies the limit of the extinction-event
    -- probabilities with the probability of their increasing union.
    change Tendsto (ENNReal.toReal ∘ fun n ↦ μ (A n)) atTop (𝓝 ((μ (⋃ n, A n)).toReal))
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hA_mono)
  have hUnion_prob_one : μ (⋃ n, A n) = 1 := by
    exact (ENNReal.toReal_eq_one_iff _).mp <|
      tendsto_nhds_unique hUnion_tendsto hMeasure_tendsto_one
  have hUnion_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, A n := by
    exact (MeasureTheory.mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hA_meas)).2 hUnion_prob_one
  filter_upwards [hUnion_ae] with ω hω
  simpa [A] using hω

/-- If the branching process hits zero almost surely, then the
canonical normalized limit vanishes almost everywhere. -/
private lemma branchingNormalizedLimit_ae_eq_zero_of_extinctionAE
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    (hExt : ∀ᵐ ω ∂μ, ∃ n, Z n ω = 0) :
    Filtration.limitProcess
      (branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal)
      (Filtration.natural Z hZ_sm) μ =ᵐ[μ] fun _ ↦ 0 := by
  let m := (galtonWatsonOffspringMean p).toReal
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  have hm_pos : 0 < m := (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).1
  rcases hZ.exists_offspring with ⟨offspring, hsucc, _hoffspring_indep, _hoffspring_law⟩
  filter_upwards
    [hExt, branchingNormalizedProcess_ae_tendsto_limitProcess
      (Z := Z) (p := p) hZ_sm hZ hvar_pos] with ω hω_ext hω_tendsto
  rcases hω_ext with ⟨n, hn⟩
  have hzero_tail : ∀ k : ℕ, Z (n + k) ω = 0 := by
    intro k
    induction k with
    | zero =>
        simpa using hn
    | succ k hk =>
        -- Proof comment: once a generation is zero, the recursion forces every later generation
        -- to stay zero because the offspring sum runs over an empty range.
        rw [← Nat.add_assoc, hsucc (n + k) ω, hk]
        simp
  have hW_eventually_zero :
      (fun k ↦ W k ω) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨n, ?_⟩
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    -- Proof comment: every normalized population value beyond the extinction time is exactly zero.
    simp [W, hzero_tail j]
  have hW_tendsto_zero : Tendsto (fun k ↦ W k ω) atTop (𝓝 (0 : ℝ)) := by
    exact tendsto_const_nhds.congr' hW_eventually_zero.symm
  exact tendsto_nhds_unique hω_tendsto hW_tendsto_zero

/-- Positive offspring variance rules out the degenerate law
`P[X₁,₁ = 1] = 1`. -/
private lemma offspringMassOne_ne_one_ofVariancePos
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    p 1 ≠ 1 := by
  intro hp1
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 p.toMeasure :=
    (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).2
  have hid_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure :=
    hmem.integrable one_le_two
  have hsq_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) p.toMeasure := by
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      MeasurableEmbedding.natCast.measurable.aestronglyMeasurable).1 hmem
  have hsupport : p.support = {1} := (PMF.apply_eq_one_iff p 1).1 hp1
  have hp_zero : ∀ k : ℕ, k ≠ 1 → p k = 0 := by
    intro k hk
    by_contra hpk
    have hk_mem : k ∈ p.support := (PMF.mem_support_iff p k).2 hpk
    have : k = 1 := by simpa [hsupport] using hk_mem
    exact hk this
  have hid_eq_one : ∫ k, (k : ℝ) ∂p.toMeasure = 1 := by
    calc
      ∫ k, (k : ℝ) ∂p.toMeasure = ∑' k : ℕ, (p k).toReal * (k : ℝ) := by
        simpa [smul_eq_mul] using PMF.integral_eq_tsum p (fun k : ℕ ↦ (k : ℝ)) hid_int
      _ = (p 1).toReal * (1 : ℝ) := by
        rw [tsum_eq_single 1]
        · simp
        · intro k hk
          simp [hp_zero k hk]
      _ = 1 := by simp [hp1]
  have hsq_eq_one : ∫ k, (k : ℝ) ^ 2 ∂p.toMeasure = 1 := by
    calc
      ∫ k, (k : ℝ) ^ 2 ∂p.toMeasure = ∑' k : ℕ, (p k).toReal * ((k : ℝ) ^ 2) := by
        simpa [smul_eq_mul] using PMF.integral_eq_tsum p (fun k : ℕ ↦ (k : ℝ) ^ 2) hsq_int
      _ = (p 1).toReal * ((1 : ℝ) ^ 2) := by
        rw [tsum_eq_single 1]
        · simp
        · intro k hk
          simp [hp_zero k hk]
      _ = 1 := by simp [hp1]
  have hvar_zero : Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure] = 0 := by
    rw [ProbabilityTheory.variance_eq_sub hmem]
    rw [show ∫ x, ((fun k : ℕ ↦ (k : ℝ)) ^ 2) x ∂p.toMeasure =
        ∫ k, (k : ℝ) ^ 2 ∂p.toMeasure by rfl]
    rw [hsq_eq_one, hid_eq_one]
    norm_num
  exact (ne_of_gt hvar_pos) hvar_zero

omit [IsProbabilityMeasure μ] in
/-- Every real-cast offspring variable has the same `L²` integrability
as the offspring law under the positive-variance hypothesis. -/
private lemma galtonWatsonOffspringMemLpTwoReal_ofVariancePos
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) (n i : ℕ) :
    MemLp (fun ω ↦ (offspring n i ω : ℝ)) 2 μ := by
  have hIdentNat : IdentDistrib (offspring n i) id μ p.toMeasure :=
    (hoffspring_law n i).identDistrib ProbabilityTheory.HasLaw.id
  have hIdentReal :
      IdentDistrib (fun ω ↦ (offspring n i ω : ℝ)) (fun k : ℕ ↦ (k : ℝ)) μ p.toMeasure :=
    -- Proof comment: transport the common offspring law through the measurable embedding `ℕ ↪ ℝ`.
    hIdentNat.comp MeasurableEmbedding.natCast.measurable
  exact (hIdentReal.memLp_iff).2 <|
    (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).2

omit [MeasurableSpace Ω] in
/-- After freezing the fresh offspring row at generation `n`, the
stopped partial sum is exactly the next generation. -/
private lemma generationSucc_eq_stoppedTextbookPartialSum
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (n : ℕ) :
    stoppedValue (partialSum (fun k ω ↦ (offspring n k ω : ℝ)))
      (fun ω ↦ (Z n ω : WithTop ℕ)) =
        fun ω ↦ (Z (n + 1) ω : ℝ) := by
  -- Proof comment: the stopped partial sum at time `Z n` is the finite prefix sum defining
  -- `Z (n + 1)`, now viewed in `ℝ`.
  funext ω
  change partialSum (fun k ω ↦ (offspring n k ω : ℝ)) (Z n ω) ω = (Z (n + 1) ω : ℝ)
  rw [partialSum_apply]
  calc
    ∑ i ∈ Finset.range (Z n ω), (offspring n i ω : ℝ)
        = (↑(∑ i ∈ Finset.range (Z n ω), offspring n i ω) : ℝ) := by
            simp
    _ = (Z (n + 1) ω : ℝ) := by
          symm
          simpa using congrArg (fun t : ℕ ↦ (t : ℝ)) (hsucc n ω)

/-- One Blackwell--Girshick step upgrades the current generation from
`L²` to the next generation and gives the one-step variance recursion. -/
private lemma galtonWatsonGenerationSucc_memLpTwo_and_varianceFormula
    (hZ_sm : ∀ n, StronglyMeasurable (Z n))
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    {n : ℕ} (hZn_memLp : MemLp (fun ω ↦ (Z n ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (Z (n + 1) ω : ℝ)) 2 μ ∧
      Var[fun ω ↦ (Z (n + 1) ω : ℝ); μ] =
        (galtonWatsonOffspringMean p).toReal ^ 2 * Var[fun ω ↦ (Z n ω : ℝ); μ] +
          μ[fun ω ↦ (Z n ω : ℝ)] * Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure] := by
  let m := (galtonWatsonOffspringMean p).toReal
  obtain ⟨offspringMeas, hoffspringMeas_meas, hsucc_meas, hoffspringMeas_indep,
      hoffspringMeas_law, _⟩ :=
    exists_measurable_offspring_modification μ Z p
      (fun n ↦ (hZ_sm n).measurable) hsucc hoffspring_indep hoffspring_law
  let X : ℕ → Ω → ℝ := fun k ω ↦ (offspringMeas n (k - 1) ω : ℝ)
  have hX_shift :
      (fun k ↦ X (k + 1)) = fun k ω ↦ (offspringMeas n k ω : ℝ) := by
    -- Proof comment: the stopped-sum indexing `X (k + 1)` matches the generation-`n` offspring row
    -- exactly after the single shift `k ↦ k - 1`.
    funext k ω
    simp [X]
  have hrow_cast_meas : Measurable (fun x : ℕ → ℕ ↦ fun k : ℕ ↦ (x k : ℝ)) := by
    -- Proof comment: the rowwise cast `ℕ^ℕ → ℝ^ℕ` is coordinatewise measurable.
    fun_prop
  have hTX_indep_nat :
      IndepFun (Z n) (fun ω ↦ fun k : ℕ ↦ offspringMeas n k ω) μ :=
    galtonWatsonGeneration_indep_offspringRow
      (Z := Z) (p := p) (μ := μ) (offspring := offspringMeas)
      hZ hsucc_meas hoffspringMeas_indep hoffspringMeas_meas n
  have hTX_indep :
      IndepFun (Z n) (fun ω ↦ fun k : ℕ ↦ X (k + 1) ω) μ := by
    have hrow_eq : (fun ω k ↦ X (k + 1) ω) = fun ω k ↦ (offspringMeas n k ω : ℝ) :=
      congrArg (fun F : ℕ → Ω → ℝ ↦ fun ω k ↦ F k ω) hX_shift
    rw [hrow_eq]
    change IndepFun (id ∘ Z n)
      ((fun x : ℕ → ℕ ↦ fun k ↦ (x k : ℝ)) ∘ fun ω k ↦ offspringMeas n k ω) μ
    exact hTX_indep_nat.comp measurable_id hrow_cast_meas
  have hX_indep_nat : iIndepFun (fun k : ℕ ↦ offspringMeas n k) μ := by
    exact hoffspringMeas_indep.precomp (g := fun k : ℕ ↦ (n, k)) <| by
      intro i j hij
      simpa using congrArg Prod.snd hij
  have hX_indep : iIndepFun (fun k ↦ X (k + 1)) μ := by
    rw [hX_shift]
    change iIndepFun (fun k ↦ (Nat.cast : ℕ → ℝ) ∘ offspringMeas n k) μ
    exact hX_indep_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ))
      (fun _ ↦ MeasurableEmbedding.natCast.measurable)
  have hX_ident : ∀ k, IdentDistrib (X (k + 1)) (X 1) μ μ := by
    intro k
    have hNat :
        IdentDistrib (offspringMeas n k) (offspringMeas n 0) μ μ :=
      (hoffspringMeas_law n k).identDistrib (hoffspringMeas_law n 0)
    have hReal :
        IdentDistrib (fun ω ↦ (offspringMeas n k ω : ℝ))
          (fun ω ↦ (offspringMeas n 0 ω : ℝ)) μ μ :=
      hNat.comp MeasurableEmbedding.natCast.measurable
    simpa [X] using hReal
  have hX1_memLp : MemLp (X 1) 2 μ := by
    -- Proof comment: every repaired offspring coordinate inherits the common `L²` bound from the
    -- finite offspring variance.
    simpa [X] using
      galtonWatsonOffspringMemLpTwoReal_ofVariancePos
        (p := p) (μ := μ) (offspring := offspringMeas) hoffspringMeas_law hvar_pos n 0
  have hstopped_eq :
      stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (Z n ω : WithTop ℕ)) =
        fun ω ↦ (Z (n + 1) ω : ℝ) := by
    -- Proof comment: the repaired successor recursion now lives in the form expected by Blackwell--Girshick.
    rw [hX_shift]
    exact generationSucc_eq_stoppedTextbookPartialSum
      (Z := Z) (offspring := offspringMeas) hsucc_meas n
  have hX1_mean : μ[X 1] = m := by
    -- Proof comment: the first textbook increment has the common offspring mean.
    simpa [X] using
      galtonWatsonOffspringIntegralReal_eq_mean_ofVariancePos
        (p := p) (μ := μ) (offspring := offspringMeas) hoffspringMeas_law hvar_pos n 0
  have hX1_ident :
      IdentDistrib (X 1) (fun k : ℕ ↦ (k : ℝ)) μ p.toMeasure := by
    have hNat :
        IdentDistrib (offspringMeas n 0) id μ p.toMeasure :=
      (hoffspringMeas_law n 0).identDistrib ProbabilityTheory.HasLaw.id
    change IdentDistrib ((Nat.cast : ℕ → ℝ) ∘ offspringMeas n 0)
      ((Nat.cast : ℕ → ℝ) ∘ id) μ p.toMeasure
    exact hNat.comp MeasurableEmbedding.natCast.measurable
  have hX1_var :
      Var[X 1; μ] = Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure] := by
    exact hX1_ident.variance_eq
  obtain ⟨hStopped_memLp, hStopped_var⟩ :=
    blackwell_girshick_variance_formula μ (Z n) X hTX_indep hX_indep hX_ident hZn_memLp hX1_memLp
  -- Proof comment: rewrite the Blackwell--Girshick stopped sum back to `Z (n + 1)` and collapse
  -- the common first and second moments of `X 1` to the offspring mean and offspring variance.
  refine ⟨?_, ?_⟩
  · simpa [hstopped_eq] using hStopped_memLp
  · have hvar_eq :
        Var[fun ω ↦ (Z (n + 1) ω : ℝ); μ] =
          (μ[X 1]) ^ 2 * Var[fun ω ↦ (Z n ω : ℝ); μ] +
            μ[fun ω ↦ (Z n ω : ℝ)] * Var[X 1; μ] := by
      simpa [hstopped_eq] using hStopped_var
    simpa [hX1_mean, hX1_var] using hvar_eq

/-- The normalized populations of a supercritical Galton–Watson process with strictly positive
offspring variance have uniformly bounded `L²` seminorms. -/
theorem IsGaltonWatsonProcess.normalized_lpTwoBound_of_supercritical
    (hZ_sm : ∀ n, StronglyMeasurable (Z n))
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    (hm : 1 < (galtonWatsonOffspringMean p).toReal) :
    ∃ C : NNReal, ∀ n,
      eLpNorm (branchingNormalizedProcess (fun k ω ↦ (Z k ω : ℝ))
        (galtonWatsonOffspringMean p).toReal n) 2 μ ≤ C := by
  let m := (galtonWatsonOffspringMean p).toReal
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  rcases hZ.exists_offspring with ⟨offspring, hsucc, hoffspring_indep, hoffspring_law⟩
  let sigmaSq : ℝ := Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]
  have hsigmaSq_nonneg : 0 ≤ sigmaSq := by
    simp [sigmaSq]
  have hm_pos : 0 < m := lt_trans zero_lt_one hm
  have hm_ne_zero : m ≠ 0 := hm_pos.ne'
  have hm_inv_nonneg : 0 ≤ (m⁻¹ : ℝ) := inv_nonneg.mpr hm_pos.le
  have hm_inv_lt_one : (m⁻¹ : ℝ) < 1 := by
    exact inv_lt_one_of_one_lt₀ hm
  have hW_mart : Martingale W (Filtration.natural Z hZ_sm) μ :=
    IsGaltonWatsonProcess.normalized_martingale (Z := Z) (p := p) hZ_sm hZ hvar_pos
  have hZ0_ae : ∀ᵐ ω ∂μ, (Z 0 ω : ℝ) = 1 := by
    filter_upwards with ω
    simpa using congrArg (fun t : ℕ ↦ (t : ℝ)) (hZ.initial ω)
  have hEZ : ∀ n, μ[fun ω ↦ (Z n ω : ℝ)] = m ^ n :=
    branchingProcess_expectation_eq_pow_mean hm_pos hW_mart hZ0_ae
  have hW_eq : ∀ n, W n = fun ω ↦ (m ^ n)⁻¹ * (Z n ω : ℝ) := by
    intro n
    funext ω
    simp [W, Pi.smul_apply, smul_eq_mul]
  have hZ_memLp : ∀ n, MemLp (fun ω ↦ (Z n ω : ℝ)) 2 μ := by
    intro n
    induction n with
    | zero =>
        have hZ0 :
            (fun ω ↦ (Z 0 ω : ℝ)) = fun _ : Ω ↦ (1 : ℝ) := by
          funext ω
          simpa using congrArg (fun t : ℕ ↦ (t : ℝ)) (hZ.initial ω)
        simpa [hZ0] using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ)
    | succ n ih =>
        exact
          (galtonWatsonGenerationSucc_memLpTwo_and_varianceFormula
            (Z := Z) (p := p) (μ := μ) hZ_sm hZ
            hsucc hoffspring_indep hoffspring_law hvar_pos ih).1
  have hW_memLp : ∀ n, MemLp (W n) 2 μ := by
    intro n
    simpa [hW_eq n] using (hZ_memLp n).const_mul ((m ^ n)⁻¹)
  have hVarW_succ :
      ∀ n, Var[W (n + 1); μ] = Var[W n; μ] + sigmaSq * (m ^ (n + 2))⁻¹ := by
    intro n
    have hstep :
        Var[fun ω ↦ (Z (n + 1) ω : ℝ); μ] =
          m ^ 2 * Var[fun ω ↦ (Z n ω : ℝ); μ] +
            μ[fun ω ↦ (Z n ω : ℝ)] * sigmaSq := by
      simpa [sigmaSq] using
        (galtonWatsonGenerationSucc_memLpTwo_and_varianceFormula
          (Z := Z) (p := p) (μ := μ) hZ_sm hZ
          hsucc hoffspring_indep hoffspring_law hvar_pos (hZ_memLp n)).2
    -- Proof comment: transport the generation-level variance recursion through the deterministic
    -- normalization `Z n ↦ W n`.
    calc
      Var[W (n + 1); μ]
          = ((m ^ (n + 1))⁻¹) ^ 2 * Var[fun ω ↦ (Z (n + 1) ω : ℝ); μ] := by
              rw [hW_eq (n + 1), ProbabilityTheory.variance_const_mul]
      _ = ((m ^ (n + 1))⁻¹) ^ 2 *
            (m ^ 2 * Var[fun ω ↦ (Z n ω : ℝ); μ] + μ[fun ω ↦ (Z n ω : ℝ)] * sigmaSq) := by
              rw [hstep]
      _ = ((m ^ n)⁻¹) ^ 2 * Var[fun ω ↦ (Z n ω : ℝ); μ] + sigmaSq * (m ^ (n + 2))⁻¹ := by
            rw [hEZ n]
            field_simp [pow_succ, hm_ne_zero]
            ring
      _ = Var[W n; μ] + sigmaSq * (m ^ (n + 2))⁻¹ := by
            rw [hW_eq n, ProbabilityTheory.variance_const_mul]
  have hVarW_formula :
      ∀ n, Var[W n; μ] = sigmaSq * ∑ i ∈ Finset.range n, (m ^ (i + 2))⁻¹ := by
    intro n
    induction n with
    | zero =>
        have hW_zero : W 0 = fun _ ↦ (1 : ℝ) :=
          branchingNormalizedProcess_zero_eq_one (Z := Z) (p := p) hZ
        rw [hW_zero, Finset.sum_range_zero, mul_zero]
        simpa [ProbabilityTheory.variance_zero] using
          (ProbabilityTheory.variance_add_const (X := (0 : Ω → ℝ)) (μ := μ) (by fun_prop) 1)
    | succ n ih =>
        -- Proof comment: unfold one normalized variance step and absorb the new summand into the
        -- finite geometric prefix.
        rw [hVarW_succ n, ih, Finset.sum_range_succ]
        ring
  have hgeom_range :
      ∀ n, ∑ i ∈ Finset.range n, (m ^ (i + 2))⁻¹ =
        ∑ i ∈ Finset.Ico 2 (n + 2), (m⁻¹ : ℝ) ^ i := by
    intro n
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [Nat.add_comm, inv_pow]
  have hVarW_bound :
      ∀ n, Var[W n; μ] ≤ sigmaSq * (((m⁻¹ : ℝ) ^ 2) / (1 - m⁻¹)) := by
    intro n
    have hgeom_le :
        ∑ i ∈ Finset.Ico 2 (n + 2), (m⁻¹ : ℝ) ^ i ≤ ((m⁻¹ : ℝ) ^ 2) / (1 - m⁻¹) :=
      geom_sum_Ico_le_of_lt_one hm_inv_nonneg hm_inv_lt_one
    rw [hVarW_formula n]
    gcongr
    calc
      ∑ i ∈ Finset.range n, (m ^ (i + 2))⁻¹
          = ∑ i ∈ Finset.Ico 2 (n + 2), (m⁻¹ : ℝ) ^ i := hgeom_range n
      _ ≤ ((m⁻¹ : ℝ) ^ 2) / (1 - m⁻¹) := hgeom_le
  have hW_expect : ∀ n, μ[W n] = (1 : ℝ) := by
    intro n
    calc
      μ[W n] = ∫ ω, (m ^ n)⁻¹ * (Z n ω : ℝ) ∂μ := by
        rw [hW_eq n]
      _ = (m ^ n)⁻¹ * μ[fun ω ↦ (Z n ω : ℝ)] := by
            simpa using
              MeasureTheory.integral_const_mul ((m ^ n)⁻¹) (fun ω ↦ (Z n ω : ℝ))
      _ = (m ^ n)⁻¹ * m ^ n := by rw [hEZ n]
      _ = 1 := by
            field_simp [pow_ne_zero n hm_ne_zero]
  have hSecondBound :
      ∀ n, μ[fun ω ↦ W n ω ^ 2] ≤ sigmaSq * (((m⁻¹ : ℝ) ^ 2) / (1 - m⁻¹)) + 1 := by
    intro n
    have hvar_sub :
        Var[W n; μ] = μ[fun ω ↦ W n ω ^ 2] - μ[W n] ^ 2 := by
      simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub (hW_memLp n)
    rw [hW_expect n] at hvar_sub
    nlinarith [hvar_sub, hVarW_bound n]
  let C : NNReal :=
    ⟨Real.sqrt (sigmaSq * (((m⁻¹ : ℝ) ^ 2) / (1 - m⁻¹)) + 1), Real.sqrt_nonneg _⟩
  refine ⟨C, ?_⟩
  intro n
  change eLpNorm (W n) 2 μ ≤ (C : ℝ≥0∞)
  rw [ENNReal.coe_nnreal_eq C]
  exact eLpNorm_two_le_of_integral_sq_le μ (hW_memLp n) (hSecondBound n)

/-- With strictly positive offspring variance and mean greater than one, the canonical limit
of the normalized Galton–Watson population has expectation one. -/
theorem IsGaltonWatsonProcess.normalized_limit_expectation_eq_one
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    (hm : 1 < (galtonWatsonOffspringMean p).toReal) :
    μ[Filtration.limitProcess
      (branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal)
      (Filtration.natural Z hZ_sm) μ] = (1 : ℝ) := by
  let ℱZ := Filtration.natural Z hZ_sm
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal
  let Wlim := Filtration.limitProcess W ℱZ μ
  have hW_mart : Martingale W ℱZ μ :=
    IsGaltonWatsonProcess.normalized_martingale (Z := Z) (p := p) hZ_sm hZ hvar_pos
  have hW_nonneg : 0 ≤ W :=
    branchingNormalizedProcess_nonneg (Z := Z) (p := p) (lt_trans zero_lt_one hm)
  obtain ⟨C, hC⟩ :=
    IsGaltonWatsonProcess.normalized_lpTwoBound_of_supercritical
      (Z := Z) (p := p) hZ_sm hZ hvar_pos hm
  have hC' : ∀ n, eLpNorm (W n) (ENNReal.ofReal (2 : ℝ)) μ ≤ C := by
    intro n
    simpa only [ENNReal.ofReal_ofNat] using hC n
  have hW_memLp : ∀ n, MemLp (W n) (ENNReal.ofReal (2 : ℝ)) μ := by
    intro n
    exact lt_of_le_of_lt (hC' n) ENNReal.coe_lt_top
  have hUI_W : UniformIntegrable W 1 μ :=
    uniformIntegrable_of_bounded_memLp_family_of_one_lt μ (p := (2 : ℝ))
      (by norm_num) hW_memLp ⟨C, hC'⟩
  have hW0 : μ[W 0] = (1 : ℝ) := by
    rw [show W 0 = fun _ ↦ (1 : ℝ) by
      exact branchingNormalizedProcess_zero_eq_one (Z := Z) (p := p) hZ]
    simp
  -- Proof comment: the `L²` bound yields uniform integrability, which identifies the
  -- terminal expectation with the initial expectation `μ[W₀] = 1`.
  have hEq :
      μ[Wlim] = μ[W 0] := by
    exact
      (nonnegative_martingale_limitProcess_expectation_eq_iff_uniformIntegrable
        (μ := μ) (ℱ := ℱZ) (X := W) hW_mart hW_nonneg).2 hUI_W
  exact hEq.trans hW0

/-- With strictly positive offspring variance and mean at most one, the canonical limit
of the normalized Galton–Watson population has expectation zero. -/
theorem IsGaltonWatsonProcess.normalized_limit_expectation_eq_zero
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    (hm_le : (galtonWatsonOffspringMean p).toReal ≤ 1) :
    μ[Filtration.limitProcess
      (branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) (galtonWatsonOffspringMean p).toReal)
      (Filtration.natural Z hZ_sm) μ] = (0 : ℝ) := by
  let m := (galtonWatsonOffspringMean p).toReal
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
  have hm_pos : 0 < m := (offspringMeanPos_memLpTwo_of_variancePos (p := p) hvar_pos).1
  have hmean_ne_top : galtonWatsonOffspringMean p ≠ ⊤ :=
    offspringMean_ne_top_of_pos (p := p) hm_pos
  have hp1_ne : p 1 ≠ 1 := offspringMassOne_ne_one_ofVariancePos (p := p) hvar_pos
  rcases galtonWatson_extinctionProbability_fixedPoints_and_supercriticality p hp1_ne with
    ⟨_, hq_lt_iff, hmean_gt_iff⟩
  have hnot_mean_gt : ¬ 1 < galtonWatsonOffspringMean p := by
    intro hmean_gt
    have hm_gt : 1 < m := by
      simpa using
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hmean_ne_top).2 hmean_gt
    exact (not_lt_of_ge hm_le) hm_gt
  have hnot_q_lt : ¬ galtonWatsonExtinctionProbability p < 1 := by
    intro hq_lt
    exact hnot_mean_gt <| hmean_gt_iff.mp <| hq_lt_iff.mp hq_lt
  have hq_eq_one : galtonWatsonExtinctionProbability p = 1 := by
    have hq_mem : galtonWatsonExtinctionProbability p ∈ Set.Icc (0 : ℝ) 1 :=
      galtonWatsonExtinctionProbability_mem_unitInterval p
    exact le_antisymm hq_mem.2 (le_of_not_gt hnot_q_lt)
  have hExt_ae :
      ∀ᵐ ω ∂μ, ∃ n, Z n ω = 0 :=
    galtonWatsonExtinctionAE_of_extinctionProbability_one
      (Z := Z) (p := p) (μ := μ) hZ_sm hZ hq_eq_one
  have hLimit_zero :
      Wlim =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    branchingNormalizedLimit_ae_eq_zero_of_extinctionAE
      (Z := Z) (p := p) (μ := μ) hZ_sm hZ hvar_pos hExt_ae
  -- Proof comment: once the limit process vanishes almost surely, its expectation is the
  -- expectation of the zero function.
  change μ[Wlim] = 0
  rw [integral_congr_ae hLimit_zero]
  simp

/-- For a Galton–Watson process `Z` with strongly measurable generations and strictly positive
offspring variance, the normalized population `Zₙ / mⁿ`, where `m` is the real offspring mean,
converges almost surely to its canonical limit for the natural filtration of `Z`. The mean
exceeds one if and only if the limit has expectation one, equivalently if its expectation is
positive. -/
theorem IsGaltonWatsonProcess.normalized_limit_tfae
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure]) :
    let m := (galtonWatsonOffspringMean p).toReal
    let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
    let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 (Wlim ω))) ∧
      List.TFAE [1 < m, μ[Wlim] = 1, 0 < μ[Wlim]] := by
  dsimp only
  let m := (galtonWatsonOffspringMean p).toReal
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
  change (∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 (Wlim ω))) ∧
    List.TFAE [1 < m, μ[Wlim] = 1, 0 < μ[Wlim]]
  refine ⟨branchingNormalizedProcess_ae_tendsto_limitProcess
    (Z := Z) (p := p) hZ_sm hZ hvar_pos, ?_⟩
  -- Proof comment: the finite-variance supercritical branch gives `μ[Wlim] = 1`, the implication
  -- `μ[Wlim] = 1 → 0 < μ[Wlim]` is immediate, and the converse to supercriticality follows from the
  -- already-proved expectation-zero branch.
  tfae_have 1 → 2 := by
    intro hm
    exact IsGaltonWatsonProcess.normalized_limit_expectation_eq_one
      (Z := Z) (p := p) (hZ_sm := hZ_sm) hZ hvar_pos hm
  tfae_have 2 → 3 := by
    intro hEqOne
    linarith
  tfae_have 3 → 1 := by
    intro hPos
    by_contra hm_not
    have hm_le : m ≤ 1 := le_of_not_gt hm_not
    have hEqZero :
        μ[Wlim] = (0 : ℝ) :=
      IsGaltonWatsonProcess.normalized_limit_expectation_eq_zero
        (Z := Z) (p := p) (hZ_sm := hZ_sm) hZ hvar_pos hm_le
    exact (not_lt_of_ge hEqZero.le hPos).elim
  tfae_finish

/-- For a Galton–Watson process `Z` with strongly measurable generations, strictly positive
offspring variance, and offspring mean greater than one, the following are equivalent:
the canonical limit of the normalized population has expectation one, its expectation is
positive, and the offspring law `p` has finite `x log⁺ x` moment. -/
theorem IsGaltonWatsonProcess.normalized_limit_expectation_tfae_of_supercritical
    (hZ : IsGaltonWatsonProcess Z μ p)
    (hvar_pos : 0 < Var[fun k : ℕ ↦ (k : ℝ); p.toMeasure])
    (hm : 1 < (galtonWatsonOffspringMean p).toReal) :
    let m := (galtonWatsonOffspringMean p).toReal
    let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
    let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
    List.TFAE [μ[Wlim] = 1, 0 < μ[Wlim], p.HasFiniteXLogXMoment] := by
  let m := (galtonWatsonOffspringMean p).toReal
  let W := branchingNormalizedProcess (fun n ω ↦ (Z n ω : ℝ)) m
  let Wlim := Filtration.limitProcess W (Filtration.natural Z hZ_sm) μ
  change List.TFAE [μ[Wlim] = 1, 0 < μ[Wlim], p.HasFiniteXLogXMoment]
  tfae_have 1 → 2 := by
    intro hEqOne
    simpa only [hEqOne] using (zero_lt_one : (0 : ℝ) < 1)
  tfae_have 2 → 3 := by
    intro _
    exact hasFiniteXLogXMoment_of_variancePos (p := p) hvar_pos
  tfae_have 3 → 1 := by
    intro _
    exact IsGaltonWatsonProcess.normalized_limit_expectation_eq_one
      (Z := Z) (p := p) (hZ_sm := hZ_sm) hZ hvar_pos hm
  tfae_finish

end ProbabilityTheory
