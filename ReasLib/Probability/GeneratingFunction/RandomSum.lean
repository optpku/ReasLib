/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.GeneratingFunction
public import ReasLib.Probability.DiscreteLaw
public import ReasLib.Probability.RandomSum
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Generating functions of random sums

On `[0, 1]`, the probability generating function of a natural-valued random
variable `X` is the expectation of `z ^ X`. The generating function of a
finite sum of independent variables is the product of their generating
functions.

When the number of summands is independent of the entire sequence of
independent, identically distributed summands, the generating function of the
random sum is the generating function of the count composed with the common
generating function of the summands.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The probability generating function of the law of a measurable
`ℕ`-valued random variable is the expectation of the power map `ω ↦ z ^ X ω`. -/
theorem pgf_natLawPMF_eq_integral (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℕ) (hX : Measurable X) (z : Set.Icc (0 : ℝ) 1) :
    (probabilityGeneratingFunction (natLawPMF P X hX) z : ℝ) =
      ∫ ω, (z : ℝ) ^ X ω ∂P := by
  have h_pow_meas : Measurable (fun n : ℕ ↦ (z : ℝ) ^ n) :=
    measurable_of_countable _
  have h_pow_integrable_law :
      Integrable (fun n : ℕ ↦ (z : ℝ) ^ n) (natLawPMF P X hX).toMeasure := by
    -- The integrand is uniformly bounded by `1` on `[0, 1]`.
    refine Integrable.of_bound h_pow_meas.aestronglyMeasurable 1 ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (pow_nonneg z.2.1 n)]
    exact pow_le_one₀ z.2.1 z.2.2
  -- Rewrite the pgf as an integral against the law of `X`, then push that integral back to `P`.
  calc
    (probabilityGeneratingFunction (natLawPMF P X hX) z : ℝ)
        = ∑' n : ℕ, ((natLawPMF P X hX) n).toReal * (z : ℝ) ^ n := by
            rw [probabilityGeneratingFunction_apply]
    _ = ∫ n, (z : ℝ) ^ n ∂(natLawPMF P X hX).toMeasure := by
          symm
          rw [PMF.integral_eq_tsum _ _ h_pow_integrable_law]
          simp [smul_eq_mul]
    _ = ∫ n, (z : ℝ) ^ n ∂(P.map X) := by
          rw [natLawPMF_toMeasure P X hX]
    _ = ∫ ω, (z : ℝ) ^ X ω ∂P := by
          rw [integral_map hX.aemeasurable h_pow_meas.aestronglyMeasurable]

/-- Under a probability measure, the probability generating function of the sum of finitely
many measurable, jointly independent `ℕ`-valued random variables equals the product of their
marginal probability generating functions at every `z ∈ [0, 1]`. -/
theorem pgf_sum_eq_prod {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℕ) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (z : Set.Icc (0 : ℝ) 1) :
    (probabilityGeneratingFunction
        (natLawPMF P (fun ω ↦ ∑ i : Fin n, X i ω)
          (Finset.measurable_fun_sum Finset.univ (fun i _ ↦ hX_meas i))) z : ℝ) =
      ∏ i : Fin n, (probabilityGeneratingFunction (natLawPMF P (X i) (hX_meas i)) z : ℝ) := by
  have h_pow_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ (z : ℝ) ^ X i ω) P := by
    exact hX_indep.comp (fun _ : Fin n ↦ fun m : ℕ ↦ (z : ℝ) ^ m)
      (fun _ ↦ measurable_of_countable _)
  have h_pow_aestrong : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ (z : ℝ) ^ X i ω) P := by
    intro i
    exact ((hX_meas i).const_pow (z : ℝ)).aestronglyMeasurable
  have h_pow_sum_eq_prod :
      (fun ω ↦ (z : ℝ) ^ ∑ i : Fin n, X i ω) =
        fun ω ↦ ∏ i : Fin n, (z : ℝ) ^ X i ω := by
    funext ω
    exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ X i ω) (z : ℝ)).symm
  rw [pgf_natLawPMF_eq_integral, h_pow_sum_eq_prod]
  calc
    ∫ ω, ∏ i : Fin n, (z : ℝ) ^ X i ω ∂P
        = ∏ i : Fin n, ∫ ω, (z : ℝ) ^ X i ω ∂P := by
            simpa using h_pow_indep.integral_fun_prod_eq_prod_integral h_pow_aestrong
    _ = ∏ i : Fin n,
          (probabilityGeneratingFunction (natLawPMF P (X i) (hX_meas i)) z : ℝ) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            exact (pgf_natLawPMF_eq_integral P (X i) (hX_meas i) z).symm

/-- The pgf of a finite partial sum of iid `ℕ`-valued random variables
is the corresponding power of the common pgf. -/
theorem integral_pow_partialSum_eq_pgf_pow (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℕ) (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) (z : Set.Icc (0 : ℝ) 1) :
    ∫ ω, (z : ℝ) ^ ∑ i : Fin n, X i ω ∂P =
      ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
  let Xn : Fin n → Ω → ℕ := fun i ω ↦ X i ω
  have hXn_meas : ∀ i : Fin n, Measurable (Xn i) := by
    intro i
    exact hX_meas i
  have hXn_indep : iIndepFun Xn P := by
    simpa [Xn] using hX_indep.precomp (g := ((↑) : Fin n → ℕ)) Fin.val_injective
  have h_pow_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ (z : ℝ) ^ Xn i ω) P := by
    -- Independence is preserved under the coordinatewise power transform.
    exact hXn_indep.comp (fun _ : Fin n ↦ fun m : ℕ ↦ (z : ℝ) ^ m)
      (fun _ ↦ measurable_of_countable _)
  have h_pow_aestrong : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ (z : ℝ) ^ Xn i ω) P := by
    intro i
    exact ((hXn_meas i).const_pow (z : ℝ)).aestronglyMeasurable
  have h_pow_sum_eq_prod :
      (fun ω ↦ (z : ℝ) ^ ∑ i : Fin n, Xn i ω) =
        fun ω ↦ ∏ i : Fin n, (z : ℝ) ^ Xn i ω := by
    -- The exponent of a finite sum turns into a finite product of powers.
    funext ω
    simpa [Xn] using
      (Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ Xn i ω) (z : ℝ)).symm
  rw [h_pow_sum_eq_prod]
  calc
    ∫ ω, ∏ i : Fin n, (z : ℝ) ^ Xn i ω ∂P
        = ∏ i : Fin n, ∫ ω, (z : ℝ) ^ Xn i ω ∂P := by
            simpa using h_pow_indep.integral_fun_prod_eq_prod_integral h_pow_aestrong
    _ = ∏ i : Fin n, ∫ ω, (z : ℝ) ^ X 0 ω ∂P := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          simpa [Xn] using
            ((hX_ident i).comp (by fun_prop)).integral_eq
    _ = (∫ ω, (z : ℝ) ^ X 0 ω ∂P) ^ n := by
          simp
    _ = ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
          rw [pgf_natLawPMF_eq_integral P (X 0) (hX_meas 0) z]

/-- On the fiber `{ω | T ω = n}`, the power of the random sum agrees with
the power of the fixed `n`-th partial sum. -/
private theorem pow_natRandomSum_eq_partialSum_on_fiber
    (T : Ω → ℕ) (X : ℕ → Ω → ℕ) (z : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Set.EqOn (fun ω ↦ (z : ℝ) ^ natRandomSum T X ω)
      (fun ω ↦ (z : ℝ) ^ ∑ i : Fin n, X i ω) {ω | T ω = n} := by
  intro ω hω
  -- On the fiber `T = n`, the random sum is definitionally the `n`-th finite partial sum.
  calc
    (z : ℝ) ^ natRandomSum T X ω =
        (z : ℝ) ^ Finset.sum (Finset.range (T ω)) (fun i ↦ X i ω) := by
      rw [natRandomSum_apply]
    _ = (z : ℝ) ^ Finset.sum (Finset.range n) (fun i ↦ X i ω) := by
      simpa using congrArg
        (fun m : ℕ ↦ (z : ℝ) ^ Finset.sum (Finset.range m) (fun i ↦ X i ω)) hω
    _ = (z : ℝ) ^ (∑ i : Fin n, X i ω) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω) n]

/-- The contribution of the fiber `{ω | T ω = n}` factors into the
probability of the fiber and the `n`-th power of the common pgf. -/
private theorem setIntegral_pow_natRandomSum_fiber
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ) (hT_meas : Measurable T)
    (X : ℕ → Ω → ℕ) (hX_meas : ∀ n, Measurable (X n))
    (hTX_indep : IndepFun T (fun ω ↦ fun n ↦ X n ω) P) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) (z : Set.Icc (0 : ℝ) 1) :
    ∫ ω in {ω | T ω = n}, (z : ℝ) ^ natRandomSum T X ω ∂P =
      ((natLawPMF P T hT_meas) n).toReal *
        ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
  let A : Set Ω := {ω | T ω = n}
  have hA_meas : MeasurableSet A := hT_meas (measurableSet_singleton n)
  have hseq_meas : Measurable (fun ω ↦ fun k ↦ X k ω) := by
    -- The whole sequence is measurable coordinatewise.
    exact Measurable.of_eval hX_meas
  have hindicator_meas :
      Measurable (Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ))) := by
    -- The singleton indicator on `ℕ` is measurable.
    classical
    simpa using measurable_const.indicator (measurableSet_singleton n)
  have hpartial_sum_meas : Measurable (fun x : ℕ → ℕ ↦ ∑ i : Fin n, x i) := by
    -- The partial-sum functional depends on finitely many measurable coordinates.
    fun_prop
  have hpartial_pow_meas :
      Measurable (fun x : ℕ → ℕ ↦ (z : ℝ) ^ ∑ i : Fin n, x i) := by
    -- Composing the partial sum with the power map keeps measurability.
    exact hpartial_sum_meas.const_pow (z : ℝ)
  have hindicator_eq :
      Set.indicator A (fun ω ↦ (z : ℝ) ^ natRandomSum T X ω) =
        fun ω ↦ Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) (T ω) *
          ((z : ℝ) ^ ∑ i : Fin n, X i ω) := by
    funext ω
    by_cases hω : T ω = n
    · have hpow :
          (z : ℝ) ^ natRandomSum T X ω = (z : ℝ) ^ ∑ i : Fin n, X i ω :=
        (pow_natRandomSum_eq_partialSum_on_fiber T X z n) hω
      -- On the fiber the indicator is `1`, so only the partial-sum term remains.
      simp [A, hω, hpow]
    · -- Off the fiber both indicator terms vanish.
      simp [A, hω]
  have hT_factor :
      ∫ ω, Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) (T ω) ∂P =
        ((natLawPMF P T hT_meas) n).toReal := by
    -- Push the singleton indicator integral to the law of `T`.
    calc
      ∫ ω, Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) (T ω) ∂P
          = ∫ k, Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) k ∂(P.map T) := by
              rw [← integral_map hT_meas.aemeasurable hindicator_meas.aestronglyMeasurable]
      _ = ∫ k in ({n} : Set ℕ), (1 : ℝ) ∂(P.map T) := by
            rw [integral_indicator (measurableSet_singleton n)]
      _ = ((natLawPMF P T hT_meas) n).toReal := by
            rw [setIntegral_one_eq_measureReal, Measure.real,
              ← PMF.toMeasure_apply_singleton (natLawPMF P T hT_meas) n
                (measurableSet_singleton n), natLawPMF_toMeasure P T hT_meas]
  have hX_factor :
      ∫ x, (z : ℝ) ^ ∑ i : Fin n, x i ∂(P.map (fun ω ↦ fun k ↦ X k ω)) =
        ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
    -- Push the partial-sum functional back to `P` and use the iid partial-sum formula.
    rw [integral_map hseq_meas.aemeasurable hpartial_pow_meas.aestronglyMeasurable]
    simpa using integral_pow_partialSum_eq_pgf_pow P X hX_meas hX_indep hX_ident n z
  -- Rewrite the fiber integral as an indicator product, factor it by independence, and evaluate
  -- each factor separately.
  calc
    ∫ ω in {ω | T ω = n}, (z : ℝ) ^ natRandomSum T X ω ∂P
        = ∫ ω, Set.indicator A (fun ω ↦ (z : ℝ) ^ natRandomSum T X ω) ω ∂P := by
            symm
            rw [integral_indicator hA_meas]
    _ = ∫ ω, Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) (T ω) *
          ((z : ℝ) ^ ∑ i : Fin n, X i ω) ∂P := by
            rw [hindicator_eq]
    _ = (∫ ω, Set.indicator ({n} : Set ℕ) (fun _ ↦ (1 : ℝ)) (T ω) ∂P) *
          ∫ ω, (z : ℝ) ^ ∑ i : Fin n, X i ω ∂P := by
            simpa using
              hTX_indep.integral_fun_comp_mul_comp hT_meas.aemeasurable hseq_meas.aemeasurable
                hindicator_meas.aestronglyMeasurable hpartial_pow_meas.aestronglyMeasurable
    _ = ((natLawPMF P T hT_meas) n).toReal *
          ∫ ω, (z : ℝ) ^ ∑ i : Fin n, X i ω ∂P := by
            rw [hT_factor]
    _ = ((natLawPMF P T hT_meas) n).toReal *
          ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
            rw [integral_pow_partialSum_eq_pgf_pow P X hX_meas hX_indep hX_ident n z]

/-- Integrating `z ^ natRandomSum` over the partition `{ω | T ω = n}`
produces the scalar series indexed by the counting variable law. -/
private theorem integral_pow_natRandomSum_eq_tsum
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ) (hT_meas : Measurable T)
    (X : ℕ → Ω → ℕ) (hX_meas : ∀ n, Measurable (X n))
    (hTX_indep : IndepFun T (fun ω ↦ fun n ↦ X n ω) P) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P) (z : Set.Icc (0 : ℝ) 1) :
    ∫ ω, (z : ℝ) ^ natRandomSum T X ω ∂P =
      ∑' n : ℕ, ((natLawPMF P T hT_meas) n).toReal *
        ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
  let A : ℕ → Set Ω := fun n ↦ {ω | T ω = n}
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact hT_meas (measurableSet_singleton n)
  have hA_disjoint : Pairwise (fun m n ↦ Disjoint (A m) (A n)) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun ω hm hn ↦ ?_
    have hm' : T ω = m := by simpa [A] using hm
    have hn' : T ω = n := by simpa [A] using hn
    exact hmn (hm'.symm.trans hn')
  have hA_union : ⋃ n, A n = Set.univ := by
    ext ω
    simp [A]
  have hpow_integrable : Integrable (fun ω ↦ (z : ℝ) ^ natRandomSum T X ω) P := by
    -- The integrand is measurable and bounded by `1` on the unit interval.
    refine Integrable.of_bound
      ((measurable_natRandomSum T hT_meas X hX_meas).const_pow (z : ℝ)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (pow_nonneg z.2.1 _)]
    exact pow_le_one₀ z.2.1 z.2.2
  have hpow_integrableOn :
      IntegrableOn (fun ω ↦ (z : ℝ) ^ natRandomSum T X ω) (⋃ n, A n) P := by
    simpa [hA_union] using hpow_integrable
  -- Decompose the integral along the measurable partition given by the values of `T`.
  calc
    ∫ ω, (z : ℝ) ^ natRandomSum T X ω ∂P
        = ∫ ω in ⋃ n, A n, (z : ℝ) ^ natRandomSum T X ω ∂P := by
            rw [hA_union, setIntegral_univ]
    _ = ∑' n, ∫ ω in A n, (z : ℝ) ^ natRandomSum T X ω ∂P := by
          rw [integral_iUnion hA_meas hA_disjoint hpow_integrableOn]
    _ = ∑' n : ℕ, ((natLawPMF P T hT_meas) n).toReal *
          ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
            refine tsum_congr fun n ↦ ?_
            simpa [A] using
              setIntegral_pow_natRandomSum_fiber P T hT_meas
                X hX_meas hTX_indep hX_indep hX_ident n z

-- Proof sketch: condition on the value of `T`, use independence of `T` from the whole sequence
-- `X` to identify the law of `natRandomSum T X` as the mixture of the laws of the finite sums,
-- apply the finite-sum pgf product formula, and finally use identical distribution to replace each
-- factor by the common pgf of `X 0`.
/-- Under a probability measure, let `T` and every `X n` be measurable and `ℕ`-valued.
If `T` is independent of the entire sequence `X`, and the `X n` are independent and each
distributed as `X 0`, then the probability generating function of the
random sum `ω ↦ ∑ i < T ω, X i ω` is obtained by evaluating the probability generating function of
`T` at the common probability generating function of the summands. -/
theorem pgf_natRandomSum_eq_comp
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ) (hT_meas : Measurable T)
    (X : ℕ → Ω → ℕ) (hX_meas : ∀ n, Measurable (X n))
    (hTX_indep : IndepFun T (fun ω ↦ fun n ↦ X n ω) P) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P) (z : Set.Icc (0 : ℝ) 1) :
    (probabilityGeneratingFunction
        (natLawPMF P (natRandomSum T X)
          (measurable_natRandomSum T hT_meas X hX_meas)) z : ℝ) =
      (probabilityGeneratingFunction (natLawPMF P T hT_meas)
        (probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z) : ℝ) :=
by
  -- Partition the integral over the fibers `{T = n}`.
  -- First rewrite the pgf of the random sum as a single expectation.
  calc
    (probabilityGeneratingFunction
        (natLawPMF P (natRandomSum T X)
          (measurable_natRandomSum T hT_meas X hX_meas)) z : ℝ)
        = ∫ ω, (z : ℝ) ^ natRandomSum T X ω ∂P := by
            rw [pgf_natLawPMF_eq_integral P (natRandomSum T X)
              (measurable_natRandomSum T hT_meas X hX_meas) z]
    _ = ∑' n : ℕ, ((natLawPMF P T hT_meas) n).toReal *
          ((probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z : ℝ)) ^ n := by
            rw [integral_pow_natRandomSum_eq_tsum P T hT_meas
              X hX_meas hTX_indep hX_indep hX_ident z]
    _ = (probabilityGeneratingFunction (natLawPMF P T hT_meas)
          (probabilityGeneratingFunction (natLawPMF P (X 0) (hX_meas 0)) z) : ℝ) := by
            symm
            rw [probabilityGeneratingFunction_apply]

end ProbabilityTheory
