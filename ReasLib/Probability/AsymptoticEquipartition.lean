/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import ReasLib.Probability.Entropy
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Surprisal
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.StrongLaw

/-!
# Asymptotic equipartition for finite alphabets

For a one-based i.i.d. source on a finite alphabet, the expected surprisal of one
symbol is the Shannon entropy of the common law. The strong law gives almost-sure
convergence of the empirical mean surprisal to that entropy. Since all observed
symbols lie in the support almost surely, the same limit holds for the negative
logarithm of the observed prefix probability divided by the prefix length.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {E : Type v}

variable [Finite E] [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]

variable (P : Measure Ω) [IsProbabilityMeasure P] (p : PMF E) (X : ℕ → Ω → E)

/-- Integrating the real-valued surprisal against a finite alphabet law `p` gives the
real value of the Shannon entropy of `p`. -/
private theorem integral_surprisal_toReal_eq_entropy :
    ∫ e, (PMF.surprisal p e).toReal ∂p.toMeasure = (entropy p).toReal := by
  have hterm :
      ∀ e : E,
        (p e).toReal * (PMF.surprisal p e).toReal =
          -((p e).toReal * Real.log ((p e).toReal)) := by
    intro e
    by_cases he : e ∈ p.support
    · -- Proof comment: on the support, the information content is the ordinary negative log.
      rw [PMF.surprisal_toReal_eq p he]
      ring
    · -- Proof comment: outside the support, the probability weight vanishes, so both sides are `0`.
      have hp : p e = 0 := by
        simpa [PMF.mem_support_iff] using he
      simp [hp, PMF.surprisal]
  -- Proof comment: expand the `PMF` integral into a finite weighted sum and rewrite each term.
  have hsum [Fintype E] :
      ∫ e, (PMF.surprisal p e).toReal ∂p.toMeasure = (entropy p).toReal := by
    rw [PMF.integral_eq_sum, entropy_toReal_eq_sum]
    simp_rw [smul_eq_mul, hterm]
    rw [← Finset.sum_neg_distrib]
  exact @hsum (Fintype.ofFinite E)

/-- Almost surely, every coordinate of a one-based i.i.d. source with common law `p`
lies in the support of `p`. -/
private theorem ae_all_mem_support_of_isIID_hasLaw
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX_law : HasLaw (X 1) p.toMeasure P) :
    ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω ∈ p.support := by
  let _ : IsProbabilityMeasure P := inferInstance
  have hsupport_meas : MeasurableSet p.support := p.support_countable.measurableSet
  have hsupport_ae : ∀ᵐ e ∂p.toMeasure, e ∈ p.support := by
    -- Proof comment: the support has full `p.toMeasure`-mass.
    change p.support ∈ ae p.toMeasure
    rw [mem_ae_iff_prob_eq_one hsupport_meas]
    exact (p.toMeasure_apply_eq_one_iff hsupport_meas).2 Set.Subset.rfl
  refine ae_all_iff.2 fun n ↦ ?_
  have hXn_law : HasLaw (X (n + 1)) p.toMeasure P := by
    -- Proof comment: identical distribution transports the common source law to every coordinate.
    simpa using (hX_iid.identDistrib 0 n).hasLaw hX_law
  have hsupport_pred_meas : Measurable fun e : E ↦ e ∈ p.support := by
    exact measurable_of_finite _
  exact
    (hXn_law.ae_iff (p := fun e : E ↦ e ∈ p.support) hsupport_pred_meas).2 hsupport_ae

-- Proof sketch: apply `ProbabilityTheory.strong_law_ae_real` to the real-valued sequence
-- `fun n ↦ fun ω ↦ (PMF.surprisal p (X (n + 1) ω)).toReal`; independence follows from
-- `hX_iid` by composing with the measurable information-content map on the finite alphabet,
-- identical distribution comes from `hX_iid`, the common law `p` is anchored by `hX_law`, and
-- the expectation is computed as `(entropy p).toReal` using `HasLaw.integral_comp` together with a
-- finite enumeration from `Fintype.ofFinite E`, `PMF.integral_eq_sum`, and `entropy_toReal_eq_sum`.
/-- For a one-based i.i.d. sequence on a finite alphabet with common law `p`, the empirical
mean of the real-valued symbol surprisals converges almost surely to the real Shannon
entropy of `p`. -/
theorem ae_tendsto_mean_surprisal
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX_law : HasLaw (X 1) p.toMeasure P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          (∑ i ∈ Finset.range n, (PMF.surprisal p (X (i + 1) ω)).toReal) / n)
        atTop (𝓝 ((entropy p).toReal)) := by
  let _ : IsProbabilityMeasure P := inferInstance
  let F : E → ℝ := fun e ↦ (PMF.surprisal p e).toReal
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (PMF.surprisal p (X (n + 1) ω)).toReal
  have hF_meas : Measurable F := by
    -- Proof comment: every function on the finite alphabet is measurable.
    exact measurable_of_finite F
  have hF_law : HasLaw F (Measure.map F p.toMeasure) p.toMeasure := by
    exact
      (show MeasurePreserving F p.toMeasure (Measure.map F p.toMeasure) from
        ⟨hF_meas, rfl⟩).hasLaw
  have hF_integrable : Integrable F p.toMeasure := by
    -- Proof comment: finite alphabets make every real-valued observable integrable.
    exact Integrable.of_finite
  have hY_iIndep : iIndepFun Y P := by
    -- Proof comment: measurable postcomposition preserves independence.
    simpa only [Y, F, Function.comp_def] using
      hX_iid.iIndepFun.comp (fun _ ↦ F) (fun _ ↦ hF_meas)
  have hY_pairwise : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := by
    -- Proof comment: pairwise independence is the two-coordinate shadow of the i.i.d. family.
    intro i j hij
    exact hY_iIndep.indepFun hij
  have hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) P P := by
    -- Proof comment: all transformed coordinates share the same distribution.
    intro n
    simpa only [Y, F, Function.comp_def, zero_add] using
      (hX_iid.identDistrib n 0).comp hF_meas
  have hY0_ident : IdentDistrib (Y 0) F P p.toMeasure := by
    have hY0_law : HasLaw (Y 0) (Measure.map F p.toMeasure) P := by
      -- Proof comment: the law of `X 1` pushes forward through the information map.
      simpa [Y, F] using hF_law.fun_comp hX_law
    exact hY0_law.identDistrib hF_law
  have hY0_integrable : Integrable (Y 0) P := by
    -- Proof comment: integrability transfers across equality in distribution.
    exact hY0_ident.integrable_iff.2 hF_integrable
  have hY0_expectation : P[Y 0] = (entropy p).toReal := by
    -- Proof comment: the mean information content of one symbol is the Shannon entropy.
    calc
      P[Y 0] = ∫ e, F e ∂p.toMeasure := by
        simpa [Y, F] using hX_law.integral_comp hF_meas.aestronglyMeasurable
      _ = (entropy p).toReal := by
        simpa [F] using integral_surprisal_toReal_eq_entropy (p := p)
  have hY_limit :
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i ω) / n) atTop (𝓝 (P[Y 0])) := by
    -- Proof comment: this is the strong law for the real-valued information-content sequence.
    exact ProbabilityTheory.strong_law_ae_real Y hY0_integrable hY_pairwise hY_ident
  -- Proof comment: the strong law now applies to the real-valued i.i.d. information sequence.
  filter_upwards [hY_limit] with ω hω
  exact hY0_expectation ▸ (by simpa [Y] using hω)

-- Proof sketch: combine `ae_tendsto_mean_surprisal` with
-- `PMF.neg_log_prefixProbability_toReal` on the full-measure event where
-- every observed symbol lies in the support of `p`, so the normalized negative log-likelihood of
-- the observed word is the empirical mean of the real-valued information contents.
/-- For a one-based i.i.d. source on a finite alphabet with common law `p`, the normalized
negative real logarithm of its prefix probability converges almost surely to the real Shannon
entropy of `p`. -/
theorem ae_tendsto_neg_log_prefixProbability_div
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX_law : HasLaw (X 1) p.toMeasure P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (-Real.log ((PMF.prefixProbability p X n ω).toReal)) / n) atTop
        (𝓝 ((entropy p).toReal)) := by
  filter_upwards
      [ae_all_mem_support_of_isIID_hasLaw (P := P) (p := p) (X := X) hX_iid hX_law,
        ae_tendsto_mean_surprisal (P := P) (p := p) (X := X) hX_iid hX_law]
      with ω hsupport hlimit
  have hseq :
      (fun n : ℕ ↦ (-Real.log ((PMF.prefixProbability p X n ω).toReal)) / n) =
        fun n : ℕ ↦
          (∑ i ∈ Finset.range n, (PMF.surprisal p (X (i + 1) ω)).toReal) / n := by
    funext n
    congr 1
    -- Proof comment: on the full-support event, path information equals the sum of symbol
    -- information contents.
    rw [PMF.neg_log_prefixProbability_toReal
      (p := p) (X := X) (n := n) (ω := ω) (hsupport := fun i ↦ hsupport i)]
    simpa using
      (Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ (PMF.surprisal p (X (i + 1) ω)).toReal) n)
  -- Proof comment: rewrite the target sequence pointwise on the full-measure support event.
  simpa only [hseq] using hlimit

end ProbabilityTheory
