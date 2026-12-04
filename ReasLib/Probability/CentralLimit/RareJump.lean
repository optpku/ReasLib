/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Probability.CentralLimitTheorem
public import ReasLib.Probability.CentralLimit.Lindeberg
public import ReasLib.Probability.Distributions.RareJump
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.RandomVariableArray.Standardized

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Indicator
import ReasLib.Probability.ConvergenceInDistribution
import ReasLib.Probability.Process.PartialSum.Convergence
import ReasLib.Probability.Process.PartialSum.Filtration

/-!
# A Gaussian limit with rare jumps

An independent rare-jump perturbation of an i.i.d. centered real sequence
of variance one vanishes in probability after summing and scaling by
`1 / √n`. The perturbed sums therefore retain the standard Gaussian weak
limit. The rare jumps still contribute to the truncated second moments,
which gives a positive lower bound on the Lindeberg expression and makes the
Lindeberg condition fail for the corresponding array.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ProbabilityTheory Topology

universe u

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Partial sums commute with pointwise addition. -/
private lemma partialSum_add
    {Ω' : Type*} [MeasurableSpace Ω'] (Y Z : ℕ → Ω' → ℝ) (n : ℕ) (ω : Ω') :
    partialSum (fun k ω' ↦ Y k ω' + Z k ω') n ω =
      partialSum Y n ω + partialSum Z n ω := by
  -- Proof comment: finite sums distribute over pointwise addition.
  simp [partialSum, Finset.sum_add_distrib]

/-- The normalized rare-jump partial sums vanish in measure because
only finitely many nonzero jumps occur almost surely. -/
private theorem normalizedRareJumpPartialSum_tendstoInMeasureZero
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P) :
    TendstoInMeasure P
      (fun n : ℕ => fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum Z n ω)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | Z n ω ≠ 0}
  have hA_prob : ∀ n, P (A n) = ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
    -- Proof comment: push the event `{Z n ≠ 0}` forward through the law of `Z n`.
    intro n
    calc
      P (A n) = (Measure.map (Z n) P) {x : ℝ | x ≠ 0} := by
        rw [show A n = (Z n) ⁻¹' {x : ℝ | x ≠ 0} by
          ext ω
          simp [A]]
        exact (Measure.map_apply (hZ_meas n) ((measurableSet_singleton (0 : ℝ)).compl)).symm
      _ = rareJumpLaw n {x : ℝ | x ≠ 0} := by
        simpa using congrArg (fun μ : Measure ℝ => μ {x : ℝ | x ≠ 0}) (hZ_law n).map_eq
      _ = ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := rareJumpLaw_nonzero_event n
  have hsquare : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
    -- Proof comment: the comparison series is the standard `p`-series with exponent `2`.
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  have hrare_summable : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
    -- Proof comment: shift the `p`-series by one to match the textbook indexing.
    simpa using
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) 1).2 hsquare
  have hA_tsum_ne_top : (∑' n, P (A n)) ≠ ⊤ := by
    -- Proof comment: the nonzero-event probabilities are exactly the summable rare-jump weights.
    rw [show (fun n ↦ P (A n)) = fun n : ℕ ↦ ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) by
      funext n
      exact hA_prob n]
    exact ne_of_lt hrare_summable.tsum_ofReal_lt_top
  exact tendstoInMeasure_inv_sqrt_mul_partialSum_of_tsum_ne_top P Z hZ_meas hA_tsum_ne_top

-- Proof sketch: the perturbation sequence `Z` has independent coordinates and is independent
-- of the i.i.d. sequence `Y`. The
-- rare-jump law `rareJumpLaw n` gives `∑ n, P[Z n ≠ 0] < ∞`, so Borel--Cantelli yields only
-- finitely many nonzero jumps almost surely. Hence the perturbation is asymptotically negligible
-- after dividing by `√n`, the row sums still converge weakly to the standard Gaussian law by the
-- iid CLT for `Y` and Slutsky, and the exceptional summands still violate the variance-normalized
-- Lindeberg condition.
/-- The normalized perturbed row sums converge in law to
`𝒩(0, 1)`. -/
private theorem rareJumpPerturbed_rowSumLaw_tendstoGaussian
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P) :
    Tendsto
      (fun n ↦ (RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).rowSumLaw P n)
      atTop
      (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  let A := RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas
  let coreSum : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum Y n ω
  let rareSum : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum Z n ω
  have hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦ hY_iid.identDistrib n 0
  have hY_indep : iIndepFun Y P := hY_iid.iIndepFun
  have hY_second : P[(Y 0) ^ (2 : ℕ)] = 1 := by
    calc
      P[(Y 0) ^ (2 : ℕ)] = Var[Y 0; P] := by
        symm
        rw [variance_eq_integral (hY_meas 0).aemeasurable, hY_mean]
        simp
      _ = 1 := hY_var
  have hCore :
      TendstoInDistribution coreSum atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    simpa [coreSum, partialSum] using
      (tendstoInDistribution_inv_sqrt_mul_sum
        (P := P) (P' := gaussianReal 0 1) (X := Y) (Y := id)
        HasLaw.id hY_mean hY_second hY_indep hY_ident)
  have hRare_tendsto :
      TendstoInMeasure P rareSum atTop (fun _ ↦ (0 : ℝ)) := by
    simpa [rareSum] using
      normalizedRareJumpPartialSum_tendstoInMeasureZero
        (P := P) (Z := Z) hZ_meas hZ_law
  have hRowEq :
      (fun n ↦ A.rowSum n) = fun n ω ↦ coreSum n ω + rareSum n ω := by
    funext n ω
    rw [RealRandomVariableArray.rowSum_standardizedAdd]
    rw [partialSum_add, mul_add]
  have hRowSumDist :
      TendstoInDistribution (fun n ↦ A.rowSum n) atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    rw [hRowEq]
    have h := hCore.add_of_tendstoInMeasure_const hRare_tendsto
      (fun n ↦ ((partialSum_measurable Z hZ_meas n).const_mul _).aemeasurable)
    have hlimit : (fun x : ℝ ↦ id x + 0) = id := funext fun x ↦ add_zero x
    rw [hlimit] at h
    exact h
  exact
    (tendstoInDistribution_iff_tendsto_limit_law
      (X := fun n ↦ A.rowSum n) (l := atTop) (μ := fun _ ↦ P)
      (Z := id) (μ' := gaussianReal 0 1) (ν := ⟨gaussianReal 0 1, inferInstance⟩)
      (hX := fun n ↦ (A.measurable_rowSum n).aemeasurable) HasLaw.id).1 hRowSumDist

/-- The normalized perturbed row sums have variance `2` from row
`8` onward. -/
private theorem rareJumpPerturbed_rowSumVariance_eq_two
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hZ_indep : iIndepFun Z P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P)
    {n : ℕ} (hn8 : 8 ≤ n) :
    Var[(RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).rowSum n; P] = 2 := by
  let A := RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas
  let coreSum : ℕ → Ω → ℝ := fun m ω ↦ (Real.sqrt (m : ℝ))⁻¹ * partialSum Y m ω
  let rareSum : ℕ → Ω → ℝ := fun m ω ↦ (Real.sqrt (m : ℝ))⁻¹ * partialSum Z m ω
  have hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ hY_iid.identDistrib m 0
  have hY_indep : iIndepFun Y P := hY_iid.iIndepFun
  have hY0_memLp_two : MemLp (Y 0) 2 P := by
    refine memLp_two_of_variance_ne_zero (hY_meas 0).aestronglyMeasurable ?_
    linarith
  have hcoreVar : ∀ {m : ℕ}, 0 < m → Var[coreSum m; P] = 1 := by
    intro m hm
    have hrow :
        (RealRandomVariableArray.standardized Y hY_meas).rowSum (m - 1) = coreSum m := by
      funext ω
      have hpredNat : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos hm
      have hpredCast : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        exact_mod_cast hpredNat
      have hsqrt : Real.sqrt (((m - 1 : ℕ) : ℝ) + 1) = Real.sqrt (m : ℝ) := by
        rw [hpredCast]
      calc
        (RealRandomVariableArray.standardized Y hY_meas).rowSum (m - 1) ω
            = ∑ x ∈ Finset.range (m - 1 + 1), Y x ω * (Real.sqrt (m : ℝ))⁻¹ := by
                rw [RealRandomVariableArray.rowSum_apply]
                change (∑ i : Fin (m - 1 + 1), Y i.1 ω / Real.sqrt (((m - 1 : ℕ) : ℝ) + 1)) = _
                simpa only [hsqrt, div_eq_mul_inv] using
                  (Fin.sum_univ_eq_sum_range
                    (fun x : ℕ ↦ Y x ω * (Real.sqrt (m : ℝ))⁻¹) (m - 1 + 1))
        _ = ∑ x ∈ Finset.range m, Y x ω * (Real.sqrt (m : ℝ))⁻¹ := by
              simp [hpredNat]
        _ = (Real.sqrt (m : ℝ))⁻¹ * ∑ x ∈ Finset.range m, Y x ω := by
              symm
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mul_comm]
        _ = coreSum m ω := rfl
    rw [← hrow]
    simpa [hY_var] using
      RealRandomVariableArray.variance_standardized_rowSum
        (Y := Y) (hY_meas := hY_meas) (P := P)
        hY_indep hY_ident hY0_memLp_two (m - 1)
  have hrareVar : ∀ {m : ℕ}, 0 < m → Var[rareSum m; P] = 1 := by
    intro m hm
    let W : Fin m → Ω → ℝ := fun i ω ↦ Z i.1 ω / Real.sqrt (m : ℝ)
    have hW_indep : iIndepFun W P := by
      let hrow : iIndepFun (fun i : Fin m ↦ Z i.1) P := hZ_indep.precomp Fin.val_injective
      exact hrow.comp (fun _ x ↦ x / Real.sqrt (m : ℝ))
          (fun _ ↦ measurable_id.div_const (Real.sqrt (m : ℝ)))
    have hW_mem : ∀ i : Fin m, MemLp (W i) 2 P := by
      intro i
      have hZi_mem : MemLp (Z i.1) 2 P := by
        simpa using
          (((hZ_law i.1).identDistrib HasLaw.id).memLp_iff.2 (rareJumpLaw_moments i.1).1)
      simpa [W, div_eq_mul_inv] using hZi_mem.mul_const ((Real.sqrt (m : ℝ))⁻¹)
    have hW_pairwise :
        Set.Pairwise (↑(Finset.univ : Finset (Fin m))) (fun i j ↦ W i ⟂ᵢ[P] W j) := by
      intro i _ j _ hij
      exact hW_indep.indepFun hij
    have hsum' : Var[∑ i, W i; P] = ∑ i : Fin m, Var[W i; P] := by
      simpa using
        ProbabilityTheory.IndepFun.variance_sum
          (μ := P) (X := W) (s := Finset.univ) (hs := fun i _ ↦ hW_mem i) hW_pairwise
    have hvar_each : ∀ i : Fin m, Var[W i; P] = 1 / (m : ℝ) := by
      intro i
      have hZi_var : Var[Z i.1; P] = 1 := by
        rw [(hZ_law i.1).variance_eq]
        exact (rareJumpLaw_moments i.1).2.2
      have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := by
        have hm_nonneg : 0 ≤ (m : ℝ) := by
          positivity
        nlinarith [Real.sq_sqrt hm_nonneg]
      have hinv_sq : (Real.sqrt (m : ℝ))⁻¹ ^ (2 : ℕ) = 1 / (m : ℝ) := by
        rw [inv_pow, pow_two, hsqrt_sq]
        simp [one_div]
      calc
        Var[W i; P] = Var[Z i.1; P] * (Real.sqrt (m : ℝ))⁻¹ ^ (2 : ℕ) := by
          simpa [W, div_eq_mul_inv] using
            (variance_mul_const ((Real.sqrt (m : ℝ))⁻¹) (Z i.1) P)
        _ = 1 / (m : ℝ) := by
              rw [hZi_var, hinv_sq]
              ring
    have hrow :
        (fun ω ↦ ∑ i : Fin m, W i ω) = rareSum m := by
      funext ω
      calc
        ∑ i : Fin m, W i ω
            = ∑ x ∈ Finset.range m, Z x ω * (Real.sqrt (m : ℝ))⁻¹ := by
                simpa [W, div_eq_mul_inv] using
                  (Fin.sum_univ_eq_sum_range
                    (fun x : ℕ ↦ Z x ω * (Real.sqrt (m : ℝ))⁻¹) m)
        _ = (Real.sqrt (m : ℝ))⁻¹ * ∑ x ∈ Finset.range m, Z x ω := by
              symm
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mul_comm]
        _ = rareSum m ω := rfl
    have hsum_fn : (fun ω ↦ ∑ i : Fin m, W i ω) = ∑ i : Fin m, W i := by
      funext ω
      simp [Finset.sum_apply]
    rw [← hrow]
    calc
      Var[(fun ω ↦ ∑ i : Fin m, W i ω); P] = Var[∑ i : Fin m, W i; P] := by
        rw [hsum_fn]
      _ = ∑ i : Fin m, Var[W i; P] := hsum'
      _ = ∑ i : Fin m, 1 / (m : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ hvar_each i
      _ = 1 := by
          have hm' : (m : ℝ) ≠ 0 := by
            exact_mod_cast hm.ne'
          simp [hm', div_eq_mul_inv]
  have hcoreRare_indep : ∀ {m : ℕ}, 0 < m → coreSum m ⟂ᵢ[P] rareSum m := by
    intro m hm
    let φ : (ℕ → ℝ) → ℝ := fun f ↦ (Real.sqrt (m : ℝ))⁻¹ * partialSum coordinateProcess m f
    have hφ : Measurable φ := by
      simpa [φ, coordinateProcess] using
        ((partialSum_measurable coordinateProcess (fun k ↦ measurable_pi_apply k) m).const_mul _)
    exact hYZ_indep.comp hφ hφ
  have hn : 0 < n := by
    omega
  have hrow :
      A.rowSum n = fun ω ↦ coreSum n ω + rareSum n ω := by
    funext ω
    rw [RealRandomVariableArray.rowSum_standardizedAdd]
    rw [partialSum_add, mul_add]
  have hcore_mem : MemLp (coreSum n) 2 P := by
    refine memLp_two_of_variance_ne_zero
      (((partialSum_measurable Y hY_meas n).const_mul _).aestronglyMeasurable) ?_
    rw [hcoreVar hn]
    norm_num
  have hrare_mem : MemLp (rareSum n) 2 P := by
    refine memLp_two_of_variance_ne_zero
      (((partialSum_measurable Z hZ_meas n).const_mul _).aestronglyMeasurable) ?_
    rw [hrareVar hn]
    norm_num
  rw [hrow]
  calc
    Var[(fun ω ↦ coreSum n ω + rareSum n ω); P]
        = Var[coreSum n; P] + Var[rareSum n; P] := by
            exact (hcoreRare_indep hn).variance_add hcore_mem hrare_mem
    _ = 2 := by
          rw [hcoreVar hn, hrareVar hn]
          norm_num

/-- Every standardized perturbed entry belongs to `L²`. -/
private theorem rareJumpPerturbedEntry_memLpTwo
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_iid : IsIID Y P)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P)
    (n k : ℕ) :
    MemLp (fun ω ↦ ((Y k ω + Z k ω) / Real.sqrt (n : ℝ))) 2 P := by
  have hY0_memLp_two : MemLp (Y 0) 2 P := by
    -- Proof comment: the variance normalization on `Y₀` gives the needed `L²` control.
    refine memLp_two_of_variance_ne_zero (hY_meas 0).aestronglyMeasurable ?_
    linarith
  have hYk_memLp_two : MemLp (Y k) 2 P := by
    -- Proof comment: i.i.d. transfers `L²` from the first coordinate to every `Y_k`.
    simpa using ((hY_iid.identDistrib k 0).memLp_iff.2 hY0_memLp_two)
  have hZk_memLp_two : MemLp (Z k) 2 P := by
    -- Proof comment: transport the rare-jump `L²` moment along the `HasLaw` hypothesis.
    simpa using
      (((hZ_law k).identDistrib HasLaw.id).memLp_iff.2 (rareJumpLaw_moments k).1)
  -- Proof comment: sums and deterministic scalings preserve membership in `L²`.
  simpa [div_eq_mul_inv] using
    (hYk_memLp_two.add hZk_memLp_two).mul_const ((Real.sqrt (n : ℝ))⁻¹)

/-- The support event `{|Y_k| < 2} ∩ {|Z_k| = k + 1}` has
probability at least `(3 / 4) * (k + 1)⁻²`. -/
private theorem rareJumpPerturbedSupportEventProbLowerBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P)
    (k : ℕ) :
    ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) ≤
      P ((Y k) ⁻¹' Set.Ioo (-2) 2 ∩ (Z k) ⁻¹' {x : ℝ | |x| = (k + 1 : ℝ)}) := by
  let C : Set Ω := (Y k) ⁻¹' Set.Ioo (-2) 2
  let D : Set Ω := (Z k) ⁻¹' {x : ℝ | |x| = (k + 1 : ℝ)}
  let B : Set Ω := C ∩ D
  have hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ hY_iid.identDistrib m 0
  have hY0_memLp_two : MemLp (Y 0) 2 P := by
    -- Proof comment: the variance hypothesis makes the reference coordinate square integrable.
    refine memLp_two_of_variance_ne_zero (hY_meas 0).aestronglyMeasurable ?_
    linarith
  have hY_mean_all : ∀ m, P[Y m] = 0 := by
    -- Proof comment: the i.i.d. family shares the same mean across coordinates.
    intro m
    rw [(hY_ident m).integral_eq, hY_mean]
  have hY_var_all : ∀ m, Var[Y m; P] = 1 := by
    -- Proof comment: the i.i.d. family also shares the same variance.
    intro m
    rw [(hY_ident m).variance_eq, hY_var]
  have hC_meas : MeasurableSet C := by
    -- Proof comment: the interval event is measurable because `Y_k` is measurable.
    dsimp [C]
    measurability
  have htail : P Cᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hYi_mem : MemLp (Y k) 2 P := by
      simpa using ((hY_ident k).memLp_iff.2 hY0_memLp_two)
    have htail' : P {ω | (2 : ℝ) ≤ |Y k ω|} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
      -- Proof comment: Chebyshev controls the complement of `|Y_k| < 2`.
      calc
        P {ω | (2 : ℝ) ≤ |Y k ω|} = P {ω | (2 : ℝ) ≤ |Y k ω - P[Y k]|} := by
          simp [hY_mean_all k]
        _ ≤ ENNReal.ofReal (Var[Y k; P] / (2 : ℝ) ^ (2 : ℕ)) := by
          exact meas_ge_le_variance_div_sq hYi_mem (by norm_num)
        _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [hY_var_all k]
          norm_num
    have hcompl : Cᶜ = {ω | (2 : ℝ) ≤ |Y k ω|} := by
      -- Proof comment: rewrite the interval complement into the absolute-value tail event.
      ext ω
      constructor
      · intro hω
        by_contra hω'
        apply hω
        have habs_lt : |Y k ω| < 2 := lt_of_not_ge hω'
        simpa [C, abs_lt] using habs_lt
      · intro hω
        intro hCω
        have habs_lt : |Y k ω| < 2 := by
          simpa [C, abs_lt] using hCω
        exact not_lt_of_ge hω habs_lt
    simpa [hcompl] using htail'
  have hC_prob : ENNReal.ofReal (3 / 4 : ℝ) ≤ P C := by
    -- Proof comment: complement control turns into a lower bound for `P(C)`.
    have hprobC : P C = 1 - P Cᶜ := by
      simpa using (prob_compl_eq_one_sub (μ := P) (s := Cᶜ) hC_meas.compl)
    have htail_real : P.real Cᶜ ≤ 1 / 4 := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      simpa using htail
    have hprobC_real : P.real C = 1 - P.real Cᶜ := by
      simpa [measureReal_def,
        ENNReal.toReal_sub_of_le (by simpa using prob_le_one (μ := P) (s := Cᶜ))] using
        congrArg ENNReal.toReal hprobC
    have hC_real : 3 / 4 ≤ P.real C := by
      rw [hprobC_real]
      nlinarith
    exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).2 hC_real
  have hD_prob : P D = ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) := by
    -- Proof comment: the `HasLaw` hypothesis identifies the absolute-value shell probability.
    calc
      P D = (Measure.map (Z k) P) {x : ℝ | |x| = (k + 1 : ℝ)} := by
        rw [show D = (Z k) ⁻¹' {x : ℝ | |x| = (k + 1 : ℝ)} by rfl]
        exact (Measure.map_apply (hZ_meas k) (by measurability)).symm
      _ = rareJumpLaw k {x : ℝ | |x| = (k + 1 : ℝ)} := by
        simpa using
          congrArg (fun μ : Measure ℝ => μ {x : ℝ | |x| = (k + 1 : ℝ)}) (hZ_law k).map_eq
      _ = ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) := rareJumpLaw_abs_eq_event k
  have hcoord_indep : Y k ⟂ᵢ[P] Z k := by
    -- Proof comment: independence of the full coordinate processes specializes to one index.
    exact hYZ_indep.comp (measurable_pi_apply k) (measurable_pi_apply k)
  have hB_prob :
      ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) ≤ P B := by
    -- Proof comment: multiply the one-coordinate lower bounds through independence.
    have hD_le : ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) ≤ P D := by
      rw [hD_prob]
    have hmul :
        ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) ≤
          P C * P D := by
      exact mul_le_mul' hC_prob hD_le
    have hinter : P B = P C * P D := by
      simpa [B, C, D] using
        hcoord_indep.measure_inter_preimage_eq_mul
          (Set.Ioo (-2) 2) {x : ℝ | |x| = (k + 1 : ℝ)} measurableSet_Ioo (by measurability)
    have hofReal_mul :
        ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) =
          ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) := by
      rw [ENNReal.ofReal_mul]
      positivity
    have hmul' :
        ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) ≤ P C * P D := by
      calc
        ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ))))
            = ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) := by
                rw [hofReal_mul]
        _ ≤ P C * P D := hmul
    rw [hinter]
    exact hmul'
  simpa [B, C, D] using hB_prob

/-- On the support event `{|Y_k| < 2} ∩ {|Z_k| = k + 1}`, the
truncated square of the standardized perturbed entry is bounded below by `((k + 1)^2) / (4 n)`. -/
private theorem rareJumpPerturbedSupportEventIndicatorLowerBound
    (Y Z : ℕ → Ω → ℝ)
    {n k : ℕ} (hn8 : 8 ≤ n) (hk : k ∈ Finset.Icc (n / 2) (n - 1))
    {ω : Ω}
    (hω :
      ω ∈ (Y k) ⁻¹' Set.Ioo (-2) 2 ∩ (Z k) ⁻¹' {x : ℝ | |x| = (k + 1 : ℝ)}) :
    ((k + 1 : ℝ) ^ (2 : ℕ)) / (4 * n) ≤
      Set.indicator
        {ω | (1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)}
        (fun ω ↦ ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)) ω := by
  have hYopen : -2 < Y k ω ∧ Y k ω < 2 := by
    -- Proof comment: unpack the `|Y_k| < 2` component of the support event.
    simpa [abs_lt] using hω.1
  have hYabs : |Y k ω| < 2 := by
    simpa [abs_lt] using hYopen
  have hZabs : |Z k ω| = (k + 1 : ℝ) := by
    -- Proof comment: the second component of the support event fixes the absolute jump size.
    simpa using hω.2
  have hk_half_nat : n / 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_small : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hk_bound : (n : ℝ) ≤ 2 * (k + 1 : ℝ) := by
    have hk_bound_nat : n ≤ 2 * (k + 1) := by
      omega
    exact_mod_cast hk_bound_nat
  have hk_four : (4 : ℝ) ≤ k := by
    have hk_four_nat : 4 ≤ k := by
      have hhalf_four : 4 ≤ n / 2 := by
        omega
      omega
    exact_mod_cast hk_four_nat
  have hn' : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have htriangle : |Z k ω| ≤ |Y k ω + Z k ω| + |Y k ω| := by
    -- Proof comment: isolate the large `Z_k` jump from the perturbation `Y_k` via the triangle inequality.
    simpa [abs_neg, add_comm, add_left_comm, add_assoc] using
      (abs_add_le (Y k ω + Z k ω) (-Y k ω))
  have habs : ((k + 1 : ℝ) / 2) < |Y k ω + Z k ω| := by
    -- Proof comment: the large jump dominates because the perturbation is bounded by `2`.
    nlinarith [htriangle, hYabs, hZabs, hk_four]
  have hc_lt :
      ((k + 1 : ℝ) ^ (2 : ℕ)) / (4 * n) <
        ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ) := by
    have habs_sq : (((k + 1 : ℝ) / 2) ^ (2 : ℕ)) < |Y k ω + Z k ω| ^ (2 : ℕ) := by
      nlinarith [habs, abs_nonneg (Y k ω + Z k ω)]
    have hsq : (((k + 1 : ℝ) / 2) ^ (2 : ℕ)) < (Y k ω + Z k ω) ^ (2 : ℕ) := by
      simpa [sq_abs] using habs_sq
    have hsqrt_sq : Real.sqrt (n : ℝ) ^ (2 : ℕ) = n := by
      have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
      simpa [pow_two] using Real.sq_sqrt hn_nonneg
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < n by omega).ne'
    rw [div_pow, hsqrt_sq]
    field_simp [hn_ne]
    nlinarith
  have hthreshold :
      (1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ) := by
    -- Proof comment: middle-half indices make the previous lower bound larger than the fixed threshold.
    have hk_half : (n : ℝ) / 2 ≤ k + 1 := by
      nlinarith [hk_bound]
    have hc_big : (1 / 32 : ℝ) < ((k + 1 : ℝ) ^ (2 : ℕ)) / (4 * n) := by
      have hn_ne : (n : ℝ) ≠ 0 := by
        exact_mod_cast (show 0 < n by omega).ne'
      field_simp [hn_ne]
      nlinarith [hk_half, hn']
    exact lt_trans hc_big hc_lt
  -- Proof comment: once the threshold event is known, the indicator opens up to the square itself.
  change ((k + 1 : ℝ) ^ (2 : ℕ)) / (4 * n) ≤
    ite (((1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)))
      (((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)) 0
  rw [ite_eq_left hthreshold]
  exact hc_lt.le

/-- Each summand in the middle half of a row contributes at least
`3 / (16 n)` to the Lindeberg truncated second-moment sum. -/
private theorem rareJumpPerturbed_lindebergTermLowerBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P)
    {n k : ℕ} (hn8 : 8 ≤ n) (hk : k ∈ Finset.Icc (n / 2) (n - 1)) :
    3 / (16 * n : ℝ) ≤
      ∫ ω, Set.indicator
        {ω | (1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)}
        (fun ω ↦ ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)) ω ∂P := by
  let entry : Ω → ℝ := fun ω ↦ ((Y k ω + Z k ω) / Real.sqrt (n : ℝ))
  let B : Set Ω := (Y k) ⁻¹' Set.Ioo (-2) 2 ∩ (Z k) ⁻¹' {x : ℝ | |x| = (k + 1 : ℝ)}
  let E : Set Ω := {ω | (1 / 32 : ℝ) < entry ω ^ (2 : ℕ)}
  let c : ℝ := ((k + 1 : ℝ) ^ (2 : ℕ)) / (4 * n)
  have hB_meas : MeasurableSet B := by
    -- Proof comment: both support constraints are measurable, hence so is their intersection.
    dsimp [B]
    measurability
  have hE_meas : MeasurableSet E := by
    -- Proof comment: the truncation event is measurable because the entry map is measurable.
    have hEntry_meas : Measurable entry := by
      dsimp [entry]
      exact ((hY_meas k).add (hZ_meas k)).div_const (Real.sqrt (n : ℝ))
    dsimp [E]
    exact measurableSet_lt measurable_const (hEntry_meas.pow_const 2)
  have hc_nonneg : 0 ≤ c := by
    -- Proof comment: the deterministic comparison constant is nonnegative.
    dsimp [c]
    positivity
  have hB_prob_real :
      (3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ))) ≤ P.real B := by
    have hB_prob :
        ENNReal.ofReal ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) ≤ P B := by
      simpa [B] using
        rareJumpPerturbedSupportEventProbLowerBound
          (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hYZ_indep hY_mean hY_var hZ_law k
    exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 hB_prob
  have hleft_int : Integrable (Set.indicator B (fun _ : Ω ↦ c)) P := by
    -- Proof comment: indicators of measurable sets preserve integrability of constants.
    exact (integrable_const c).indicator hB_meas
  have hEntry_mem : MemLp entry 2 P := by
    -- Proof comment: use the dedicated entrywise `L²` lemma instead of the global Lindeberg hypothesis.
    simpa [entry] using
      rareJumpPerturbedEntry_memLpTwo
        (P := P) (Y := Y) (Z := Z) hY_meas hY_iid hY_var hZ_law n k
  have hright_int : Integrable (Set.indicator E (fun ω ↦ entry ω ^ (2 : ℕ))) P := by
    -- Proof comment: square integrability of the entry yields integrability of the truncated square.
    exact hEntry_mem.integrable_sq.indicator hE_meas
  have hmono :
      ∀ᵐ ω ∂P, Set.indicator B (fun _ : Ω ↦ c) ω ≤ Set.indicator E (fun ω ↦ entry ω ^ (2 : ℕ)) ω := by
    -- Proof comment: on `B` we use the deterministic lower bound, and off `B` the left indicator vanishes.
    filter_upwards [] with ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      exact
        rareJumpPerturbedSupportEventIndicatorLowerBound
          (Y := Y) (Z := Z) hn8 hk (by simpa [B] using hω)
    · rw [Set.indicator_of_notMem hω]
      by_cases hωE : ω ∈ E
      · rw [Set.indicator_of_mem hωE]
        positivity
      · rw [Set.indicator_of_notMem hωE]
  have hconst_le :
      c * P.real B ≤ ∫ ω, Set.indicator E (fun ω ↦ entry ω ^ (2 : ℕ)) ω ∂P := by
    -- Proof comment: compare the target integral with the constant lower bound on `B`.
    calc
      c * P.real B = ∫ ω, Set.indicator B (fun _ : Ω ↦ c) ω ∂P := by
        simpa [c, B, mul_comm] using (integral_indicator_const c hB_meas).symm
      _ ≤ ∫ ω, Set.indicator E (fun ω ↦ entry ω ^ (2 : ℕ)) ω ∂P := by
          exact integral_mono_ae hleft_int hright_int hmono
  have hprob_bound : 3 / (16 * n : ℝ) ≤ c * P.real B := by
    -- Proof comment: combine the probability lower bound for `B` with the deterministic constant `c`.
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < n by omega).ne'
    have hmul := mul_le_mul_of_nonneg_left hB_prob_real hc_nonneg
    have hconst :
        c * ((3 / 4 : ℝ) * (1 / ((k + 1 : ℝ) ^ (2 : ℕ)))) = 3 / (16 * n : ℝ) := by
      dsimp [c]
      field_simp [hn_ne, show ((k + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 by positivity]
      ring
    rw [← hconst]
    exact hmul
  -- Proof comment: chaining the probability estimate with the integral comparison gives the desired term bound.
  exact le_trans hprob_bound hconst_le

/-- The perturbed array's Lindeberg function stays uniformly away
from `0` along the tail. -/
private theorem rareJumpPerturbed_lindebergLowerBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hZ_indep : iIndepFun Z P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P) :
    ∀ᶠ n in atTop,
      3 / 64 ≤
        (RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).lindebergFunction P (1 / 8) n := by
  let A := RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas
  refine Filter.eventually_atTop.2 ⟨8, fun n hn8 ↦ ?_⟩
  let term : ℕ → ℝ := fun k ↦
    ∫ ω, Set.indicator
      {ω | (1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)}
      (fun ω ↦ ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)) ω ∂P
  have hterm_nonneg : ∀ k, 0 ≤ term k := by
    intro k
    refine integral_nonneg fun ω ↦ ?_
    change
      0 ≤
        ite ((1 / 32 : ℝ) < ((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ))
          (((Y k ω + Z k ω) / Real.sqrt (n : ℝ)) ^ (2 : ℕ)) 0
    split_ifs <;> positivity
  have hsum_Icc :
      Finset.sum (Finset.Icc (n / 2) (n - 1)) (fun _ : ℕ ↦ 3 / (16 * n : ℝ)) ≤
        Finset.sum (Finset.Icc (n / 2) (n - 1)) term := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact
      rareJumpPerturbed_lindebergTermLowerBound
        (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hYZ_indep hY_mean hY_var hZ_law
        hn8 hk
  have hsubset : Finset.Icc (n / 2) (n - 1) ⊆ Finset.range n := by
    intro k hk
    have hk_upper : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hn_pos : 0 < n := by omega
    exact Finset.mem_range.mpr (by omega)
  have hsum_subset :
      Finset.sum (Finset.Icc (n / 2) (n - 1)) term ≤ Finset.sum (Finset.range n) term := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k hk hnot ↦ hterm_nonneg k)
  have hcard : (Finset.Icc (n / 2) (n - 1)).card = n - n / 2 := by
    rw [Nat.card_Icc]
    omega
  have hsum_const :
      Finset.sum (Finset.Icc (n / 2) (n - 1)) (fun _ : ℕ ↦ 3 / (16 * n : ℝ)) =
        (((n - n / 2 : ℕ) : ℝ) * (3 / (16 * n : ℝ))) := by
    simp [Finset.sum_const, hcard, nsmul_eq_mul]
  have hn' : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hmain : 3 / 64 ≤ (1 / 2 : ℝ) * Finset.sum (Finset.range n) term := by
    have hcount :
        (((n - n / 2 : ℕ) : ℝ) * (3 / (16 * n : ℝ))) ≤ Finset.sum (Finset.range n) term := by
      have hsum_Icc' :
          (((n - n / 2 : ℕ) : ℝ) * (3 / (16 * n : ℝ))) ≤ (Finset.Icc (n / 2) (n - 1)).sum term := by
        rw [← hsum_const]
        exact hsum_Icc
      exact le_trans hsum_Icc' (by simpa using hsum_subset)
    have hhalf : (3 / 32 : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) * (3 / (16 * n : ℝ)) := by
      have hn_ge_nat : n ≤ 2 * (n - n / 2) := by
        omega
      have hn_ge : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
        have hdouble : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
          exact_mod_cast hn_ge_nat
        nlinarith
      have hfactor_nonneg : 0 ≤ 3 / (16 * n : ℝ) := by positivity
      have hscaled :
          (n : ℝ) / 2 * (3 / (16 * n : ℝ)) ≤ ((n - n / 2 : ℕ) : ℝ) * (3 / (16 * n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hn_ge hfactor_nonneg
      have hmul : (n : ℝ) / 2 * (3 / (16 * n : ℝ)) = (3 / 32 : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          exact_mod_cast (show 0 < n by omega).ne'
        field_simp [hn_ne]
        ring
      rw [← hmul]
      exact hscaled
    nlinarith
  have hsum_basic :
      (∑ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator
            {ω | (1 / 32 : ℝ) < (A n i ω) ^ (2 : ℕ)}
            (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P
        ) = Finset.sum (Finset.range n) term := by
    exact Fin.sum_univ_eq_sum_range term n
  have hsum_eq_two :
      (∑ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator
            {ω | (1 / 8 : ℝ) ^ (2 : ℕ) * 2 < (A n i ω) ^ (2 : ℕ)}
            (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P
        ) = Finset.sum (Finset.range n) term := by
    have hthreshold : (1 / 8 : ℝ) ^ (2 : ℕ) * 2 = 1 / 32 := by
      norm_num
    have hterm_eq :
        ∀ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator
            {ω | (1 / 8 : ℝ) ^ (2 : ℕ) * 2 < (A n i ω) ^ (2 : ℕ)}
            (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P =
            ∫ ω, Set.indicator
              {ω | (1 / 32 : ℝ) < (A n i ω) ^ (2 : ℕ)}
              (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [] with ω
      rw [hthreshold]
    calc
      (∑ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator
            {ω | (1 / 8 : ℝ) ^ (2 : ℕ) * 2 < (A n i ω) ^ (2 : ℕ)}
            (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P)
          =
            ∑ i : Fin (A.rowLength n),
              ∫ ω, Set.indicator
                {ω | (1 / 32 : ℝ) < (A n i ω) ^ (2 : ℕ)}
                (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂P := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact hterm_eq i
      _ = Finset.sum (Finset.range n) term := hsum_basic
  calc
    3 / 64 ≤ (1 / 2 : ℝ) * Finset.sum (Finset.range n) term := hmain
    _ = A.lindebergFunction P (1 / 8) n := by
          rw [RealRandomVariableArray.lindebergFunction_def]
          rw [rareJumpPerturbed_rowSumVariance_eq_two
            (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hZ_indep hYZ_indep hY_var hZ_law
            hn8]
          rw [hsum_eq_two]
          norm_num

/-- The rare jumps force a uniform positive lower bound on the
Lindeberg function, so the perturbed array is not Lindeberg. -/
private theorem rareJumpPerturbed_notSatisfiesLindeberg
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hZ_indep : iIndepFun Z P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P) :
    ¬ (RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).SatisfiesLindebergCondition P := by
  let A := RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas
  intro hL
  have hlower :
      ∀ᶠ n in atTop, 3 / 64 ≤ A.lindebergFunction P (1 / 8) n := by
    simpa [A] using
      rareJumpPerturbed_lindebergLowerBound
        (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hZ_indep hYZ_indep
        hY_mean hY_var hZ_law
  have hsmall : ∀ᶠ n in atTop, A.lindebergFunction P (1 / 8) n < 3 / 128 := by
    exact (hL.lindeberg_tendsto (show 0 < (1 / 8 : ℝ) by norm_num)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 3 / 128 by norm_num))
  rcases Filter.eventually_atTop.1 hlower with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.1 hsmall with ⟨N2, hN2⟩
  let n : ℕ := max N1 N2
  have hnlow : 3 / 64 ≤ A.lindebergFunction P (1 / 8) n := hN1 n (le_max_left _ _)
  have hnsmall : A.lindebergFunction P (1 / 8) n < 3 / 128 := hN2 n (le_max_right _ _)
  have hbound : 3 / 128 ≤ A.lindebergFunction P (1 / 8) n := by
    have : (3 / 128 : ℝ) ≤ 3 / 64 := by norm_num
    exact le_trans this hnlow
  exact (not_lt_of_ge hbound hnsmall).elim

/-- Let `Y` be a coordinatewise measurable i.i.d. real sequence with mean zero and variance one.
Let `Z` be a coordinatewise measurable sequence of independent rare jumps with coordinate laws
`rareJumpLaw k`, independent of the whole sequence `Y`. The laws of the normalized sums
`n^{-1/2} ∑_{k < n} (Y_k + Z_k)` converge weakly to `𝒩(0, 1)`, while the corresponding
standardized array fails the Lindeberg condition. -/
theorem rareJump_clt_not_lindeberg
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : ℕ → Ω → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hY_iid : IsIID Y P)
    (hZ_indep : iIndepFun Z P)
    (hYZ_indep : IndepFun (fun ω ↦ fun n : ℕ ↦ Y n ω) (fun ω ↦ fun n : ℕ ↦ Z n ω) P)
    (hY_mean : P[Y 0] = 0)
    (hY_var : Var[Y 0; P] = 1)
    (hZ_law : ∀ n, HasLaw (Z n) (rareJumpLaw n) P) :
    Tendsto
      (fun n ↦ (RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).rowSumLaw P n)
      atTop
      (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) ∧
    ¬ (RealRandomVariableArray.standardizedAdd Y Z hY_meas hZ_meas).SatisfiesLindebergCondition P :=
  by
  -- Proof comment: reuse the CLT helper and the lower-bound contradiction for the Lindeberg
  -- function.
  refine ⟨?_, ?_⟩
  · exact
      rareJumpPerturbed_rowSumLaw_tendstoGaussian
        (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hY_mean hY_var hZ_law
  · exact
      rareJumpPerturbed_notSatisfiesLindeberg
        (P := P) (Y := Y) (Z := Z) hY_meas hZ_meas hY_iid hZ_indep hYZ_indep
        hY_mean hY_var hZ_law

end ProbabilityTheory
