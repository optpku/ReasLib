/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import ReasLib.Probability.Independence.IID
import Mathlib.Probability.IdentDistribIndep
import ReasLib.Probability.Independence.Dirac

/-!
# Convergence of coordinates of an i.i.d. sequence

The tail sequence `X (n + 1)` converges in distribution to `X 0` because
all coordinates have the same law. For a sequence in a second-countable
metric space with a non-Dirac common law, the tail does not converge in
probability to `X 0`. The distances from `X 0` to the tail coordinates
have a common law, and convergence in probability would force this law to
be concentrated at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

universe u v

section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type v} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

namespace ProbabilityTheory

/-- If every tail coordinate `X (n + 1)` has the same law as `X 0`, the tail converges in
distribution to `X 0`. -/
private theorem tail_tendstoInDistribution_of_identDistrib
    {X : ℕ → Ω → E}
    (hX_ident : ∀ n : ℕ, IdentDistrib (X (n + 1)) (X 0) μ μ) :
    TendstoInDistribution (fun n ↦ X (n + 1)) atTop (X 0) (fun _ ↦ μ) μ := by
  -- Proof comment: apply the constant-law convergence theorem to the tail family, using the first
  -- tail variable `X 1` as the reference coordinate.
  refine tendstoInDistribution_of_identDistrib 0 ?_ (hX_ident 0)
  intro j
  -- Proof comment: every tail coordinate has the same law as `X 0`, hence also as `X 1`.
  exact (hX_ident 0).trans (hX_ident j).symm

end ProbabilityTheory

/-- If `X 0, X 1, X 2, ...` are i.i.d., then the tail sequence `X (n + 1)`
converges in distribution to `X 0`. -/
theorem IsIID.tail_tendstoInDistribution
    {X : ℕ → Ω → E}
    (hX_iid : IsIID X μ) :
    TendstoInDistribution (fun n ↦ X (n + 1)) atTop (X 0) (fun _ ↦ μ) μ := by
  -- Proof comment: specialize the previous tail-law lemma to the pairwise identical laws coming
  -- from the i.i.d. hypothesis.
  exact tail_tendstoInDistribution_of_identDistrib fun n ↦ hX_iid.identDistrib (n + 1) 0

end

section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type v} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
variable [BorelSpace E]

namespace ProbabilityTheory

/-- In an i.i.d. sequence, the distance from `X 0` to any tail coordinate `X (n + 1)` has the
same law as the distance from `X 0` to `X 1`. -/
private lemma identDistrib_tailDist_first
    {X : ℕ → Ω → E}
    (hX_iid : IsIID X μ) (n : ℕ) :
    IdentDistrib (fun ω ↦ dist (X (n + 1) ω) (X 0 ω))
      (fun ω ↦ dist (X 1 ω) (X 0 ω)) μ μ := by
  have hX0_meas : AEMeasurable (X 0) μ := (hX_iid.identDistrib 0 0).aemeasurable_fst
  have hpair :
      IdentDistrib (fun ω ↦ (X (n + 1) ω, X 0 ω))
        (fun ω ↦ (X 1 ω, X 0 ω)) μ μ := by
    -- Proof comment: pair the common marginal law with the fixed `X 0` marginal and use the
    -- independence of distinct coordinates.
    refine ProbabilityTheory.IdentDistrib.prodMk
      (hX_iid.identDistrib (n + 1) 1) (ProbabilityTheory.IdentDistrib.refl hX0_meas) ?_ ?_
    · exact hX_iid.iIndepFun.indepFun (Nat.succ_ne_zero n)
    · exact hX_iid.iIndepFun.indepFun (by decide : (1 : ℕ) ≠ 0)
  -- Proof comment: push the pair law through the measurable distance map.
  exact hpair.comp (measurable_fst.dist measurable_snd)

end ProbabilityTheory

/-- If `X 0, X 1, X 2, ...` are independent, identically distributed, and the
common law is not a Dirac mass, then the tail sequence `X (n + 1)` does not converge in probability to
`X 0`. -/
theorem IsIID.tail_not_tendstoInMeasure
    {X : ℕ → Ω → E}
    (hX_iid : IsIID X μ)
    (h_nontrivial : ¬ ∃ c : E, μ.map (X 0) = Measure.dirac c) :
    ¬ TendstoInMeasure μ (fun n ↦ X (n + 1)) atTop (X 0) := by
  intro h_tendsto
  have hdist_tendsto := (tendstoInMeasure_iff_dist.mp h_tendsto)
  have hdist_zero :
      ∀ n : ℕ, μ {ω | (1 : ℝ) / (n + 1) ≤ dist (X 1 ω) (X 0 ω)} = 0 := by
    intro n
    have hconst :
        Tendsto (fun _ : ℕ ↦ μ {ω | (1 : ℝ) / (n + 1) ≤ dist (X 1 ω) (X 0 ω)}) atTop (𝓝 0) := by
      -- Proof comment: each distance-threshold probability is constant in `n` because the law of
      -- `dist (X (n + 1), X 0)` is the same as the law of `dist (X 1, X 0)`.
      convert hdist_tendsto ((1 : ℝ) / (n + 1)) (by positivity) using 1
      ext m
      exact
        ((identDistrib_tailDist_first hX_iid m).measure_mem_eq measurableSet_Ici).symm
    exact tendsto_const_nhds_iff.mp hconst
  have hdist_ne_zero :
      μ {ω | dist (X 1 ω) (X 0 ω) ≠ 0} = 0 := by
    have h_union :
        {ω | dist (X 1 ω) (X 0 ω) ≠ 0}
          = ⋃ n : ℕ, {ω | (1 : ℝ) / (n + 1) ≤ dist (X 1 ω) (X 0 ω)} := by
      ext ω
      constructor
      · intro hω
        have hdist_pos : 0 < dist (X 1 ω) (X 0 ω) := lt_of_le_of_ne dist_nonneg hω.symm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdist_pos
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        simp only [Set.mem_ofPred_eq]
        exact le_of_lt hn
      · intro hω
        rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
        exact fun hdist_zero ↦ by
          have : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
          simpa [hdist_zero] using lt_of_lt_of_le this hn
    rw [h_union, measure_iUnion_null_iff]
    intro n
    exact hdist_zero n
  have hdist_ae : ∀ᵐ ω ∂μ, dist (X 1 ω) (X 0 ω) = 0 := by
    rw [ae_iff]
    simpa using hdist_ne_zero
  have hX1_eq_X0 : X 1 =ᵐ[μ] X 0 := by
    -- Proof comment: the distance vanishes almost surely, so the first tail variable agrees with
    -- `X 0` almost surely.
    filter_upwards [hdist_ae] with ω hω
    exact dist_eq_zero.mp hω
  obtain ⟨c, hc⟩ :=
    IndepFun.exists_map_eq_dirac_of_identDistrib_of_ae_eq
      (hX_iid.identDistrib 1 0)
      (hX_iid.iIndepFun.indepFun (by norm_num : (1 : ℕ) ≠ 0))
      hX1_eq_X0
  exact h_nontrivial ⟨c, (hX_iid.identDistrib 1 0).map_eq.symm.trans hc⟩

end
