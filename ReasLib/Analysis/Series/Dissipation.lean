/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai, Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Topology.Sequences
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dissipation and summable errors

A one-step storage inequality bounds the accumulated dissipation by telescoping.
For nonnegative storage this yields summability of nonnegative dissipation. The
results also cover two positively weighted dissipation terms and summable
additive forcing.

A nonnegative energy with summable additive or affine errors has a finite limit.
A subsequence tending to zero then forces the full sequence to tend to zero.
A coercive lower bound on storage transfers convergence to the quantity it controls.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

open scoped BigOperators
open Filter

/-- Summing a one-step storage inequality bounds the final storage plus accumulated
dissipation by the initial storage, with no sign condition on either sequence. -/
public theorem Real.add_sum_range_le_initial_of_descent {U D : ℕ → ℝ}
    (hstep : ∀ k, U (k + 1) + D k ≤ U k) (N : ℕ) :
    U N + ∑ k ∈ Finset.range N, D k ≤ U 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep N]

/-- Dissipation is summable when both sequences are nonnegative and each storage
decrease bounds the corresponding dissipation term. -/
public theorem Real.summable_of_nonneg_of_storage_descent {U D : ℕ → ℝ}
    (hU : ∀ k, 0 ≤ U k) (hD : ∀ k, 0 ≤ D k)
    (hstep : ∀ k, U (k + 1) + D k ≤ U k) : Summable D := by
  exact Real.summable_of_nonneg_of_le_sub hU hD (fun k ↦ le_sub_iff_add_le.mpr
    (by simpa only [add_comm] using hstep k))

/-- Two nonnegative dissipation sequences are separately summable if a nonnegative
storage decreases by at least their sum with fixed positive weights. -/
public theorem ADMM.ConvergenceProof.storage_two_dissipations_summable {U F R : ℕ → ℝ} {ω ε : ℝ}
    (hω : 0 < ω) (hε : 0 < ε)
    (hU : ∀ k, 0 ≤ U k) (hF : ∀ k, 0 ≤ F k) (hR : ∀ k, 0 ≤ R k)
    (hstep : ∀ k, U (k + 1) + ω * F k + ε * R k ≤ U k) :
    Summable F ∧ Summable R := by
  have hFstep : ∀ k, U (k + 1) + ω * F k ≤ U k := by
    intro k
    linarith [hstep k, mul_nonneg hε.le (hR k)]
  have hRstep : ∀ k, U (k + 1) + ε * R k ≤ U k := by
    intro k
    linarith [hstep k, mul_nonneg hω.le (hF k)]
  have hFs := Real.summable_of_nonneg_of_storage_descent hU
    (fun k ↦ mul_nonneg hω.le (hF k)) hFstep
  have hRs := Real.summable_of_nonneg_of_storage_descent hU
    (fun k ↦ mul_nonneg hε.le (hR k)) hRstep
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul] using hFs.mul_left ω⁻¹
  · simpa only [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] using hRs.mul_left ε⁻¹

/-- Storage descent with nonnegative dissipation makes storage nonincreasing. -/
public theorem Real.antitone_of_nonneg_dissipation {U D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (hstep : ∀ k, U (k + 1) + D k ≤ U k) : Antitone U := by
  apply antitone_nat_of_succ_le
  intro k
  linarith [hstep k, hD k]

/-- The coercive lower bound and descent control every state square uniformly. -/
public theorem ADMM.ConvergenceProof.storage_coercive_bound {U S : ℕ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hlower : ∀ k, ζ * S k ≤ U k) (hU : Antitone U) (k : ℕ) :
    S k ≤ U 0 / ζ := by
  apply (le_div_iff₀ hζ).2
  simpa only [mul_comm] using (hlower k).trans (hU (Nat.zero_le k))

/-- A nonincreasing real storage sequence that converges to zero along a strictly
monotone subsequence converges to zero on the full sequence. -/
public theorem Real.tendsto_zero_of_antitone_of_subsequence {U : ℕ → ℝ}
    (hU : Antitone U) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hsub : Tendsto (U ∘ σ) atTop (nhds 0)) : Tendsto U atTop (nhds 0) := by
  exact (tendsto_iff_tendsto_subseq_of_antitone hU hσ.tendsto_atTop).2 hsub

/-- Coercivity turns vanishing storage into vanishing nonnegative state square. -/
public theorem ADMM.ConvergenceProof.storage_coercive_tendsto_zero {U S : ℕ → ℝ} {ζ : ℝ}
    (hζ : 0 < ζ) (hS : ∀ k, 0 ≤ S k) (hlower : ∀ k, ζ * S k ≤ U k)
    (hU : Tendsto U atTop (nhds 0)) : Tendsto S atTop (nhds 0) := by
  apply squeeze_zero hS
  · intro k
    exact (le_div_iff₀ hζ).2 (by simpa only [mul_comm] using hlower k)
  · simpa only [zero_div] using hU.div_const ζ

/-- Nonnegative dissipation is summable if a nonnegative energy decreases by at
least that dissipation up to a summable nonnegative forcing term. -/
public theorem ADMM.ConvergenceProof.energy_forced_dissipation_summable {L D R : ℕ → ℝ}
    (hL : ∀ k, 0 ≤ L k) (hD : ∀ k, 0 ≤ D k) (hR : ∀ k, 0 ≤ R k)
    (hRs : Summable R) (hstep : ∀ k, L (k + 1) + D k ≤ L k + R k) :
    Summable D := by
  have hsum : ∀ N, L N + ∑ k ∈ Finset.range N, D k ≤
      L 0 + ∑ k ∈ Finset.range N, R k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [hstep N]
  apply summable_of_sum_range_le hD (c := L 0 + ∑' k, R k)
  intro N
  have hRbound := hRs.sum_le_tsum (Finset.range N) (fun k _ ↦ hR k)
  linarith [hsum N, hL N]

/-- An energy with summable nonnegative errors has a finite limit. Subtracting
accumulated errors produces an ordinary nonincreasing, bounded-below sequence. -/
public theorem Real.exists_tendsto_of_add_summable_error {L R : ℕ → ℝ}
    (hL : ∀ k, 0 ≤ L k) (hR : ∀ k, 0 ≤ R k) (hRs : Summable R)
    (hstep : ∀ k, L (k + 1) ≤ L k + R k) :
    ∃ l : ℝ, Tendsto L atTop (nhds l) := by
  let V : ℕ → ℝ := fun k ↦ L k - ∑ j ∈ Finset.range k, R j
  have hV : Antitone V := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp only [V]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have hbdd : BddBelow (Set.range V) := by
    refine ⟨-(∑' k, R k), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hsum := hRs.sum_le_tsum (Finset.range k) (fun j _ ↦ hR j)
    dsimp only [V]
    linarith [hL k]
  have hlim := (tendsto_atTop_ciInf hV hbdd).add hRs.hasSum.tendsto_sum_nat
  refine ⟨iInf V + ∑' k, R k, ?_⟩
  simpa only [V, sub_add_cancel] using hlim

/-- If real sequences `φ` and `δ` are both nonnegative, `δ` is summable, and
`φ (k + 1) ≤ (1 + δ k) * φ k + δ k` at every natural index `k`, then `φ` converges
to a finite real limit. -/
public theorem Real.exists_tendsto_of_summable_affine_error
    {φ δ : ℕ → ℝ}
    (hφ_nonneg : ∀ k, 0 ≤ φ k)
    (hδ_nonneg : ∀ k, 0 ≤ δ k)
    (hrec : ∀ k, φ (k + 1) ≤ (1 + δ k) * φ k + δ k)
    (hδ_summable : Summable δ) :
    ∃ l : ℝ, Tendsto φ atTop (nhds l) := by
  let P : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, (1 + δ i)
  let ψ : ℕ → ℝ := fun k ↦ (φ k + 1) / P k
  have hP_pos : ∀ k, 0 < P k := by
    intro k
    dsimp [P]
    refine Finset.prod_pos fun i _ ↦ ?_
    linarith [hδ_nonneg i]
  have hψ_step : ∀ k, ψ (k + 1) ≤ ψ k := by
    intro k
    have hPk_pos : 0 < P k := hP_pos k
    have hδk_pos : 0 < 1 + δ k := by
      linarith [hδ_nonneg k]
    have hdenom_pos : 0 < P k * (1 + δ k) := mul_pos hPk_pos hδk_pos
    dsimp [ψ]
    rw [show P (k + 1) = P k * (1 + δ k) by
      simp [P, Finset.prod_range_succ]]
    rw [div_le_iff₀ hdenom_pos]
    have hψ_mul : ψ k * P k = φ k + 1 := by
      exact div_mul_cancel₀ _ hPk_pos.ne'
    calc
      φ (k + 1) + 1 ≤ (1 + δ k) * φ k + δ k + 1 := by
        linarith [hrec k]
      _ = (1 + δ k) * (φ k + 1) := by
        ring
      _ = (1 + δ k) * (ψ k * P k) := by
        rw [hψ_mul]
      _ = ψ k * (P k * (1 + δ k)) := by
        ring
  have hψ_anti : Antitone ψ := antitone_nat_of_succ_le hψ_step
  have hψ_nonneg : ∀ k, 0 ≤ ψ k := by
    intro k
    have hPk_pos : 0 < P k := hP_pos k
    dsimp [ψ]
    exact div_nonneg (by linarith [hφ_nonneg k]) hPk_pos.le
  have hψ_bddBelow : BddBelow (Set.range ψ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hψ_nonneg k
  have hψ_tendsto : Tendsto ψ atTop (nhds (⨅ k, ψ k)) :=
    tendsto_atTop_ciInf hψ_anti hψ_bddBelow
  have hP_tendsto : Tendsto P atTop (nhds (∏' i, (1 + δ i))) := by
    have hmult : Multipliable (fun i ↦ 1 + δ i) :=
      Real.multipliable_one_add_of_summable hδ_summable
    exact hmult.hasProd.tendsto_prod_nat
  have hφ_add_one :
      Tendsto (fun k ↦ φ k + 1) atTop (nhds ((⨅ k, ψ k) * ∏' i, (1 + δ i))) := by
    have hmul :
        Tendsto (fun k ↦ ψ k * P k) atTop (nhds ((⨅ k, ψ k) * ∏' i, (1 + δ i))) :=
      hψ_tendsto.mul hP_tendsto
    refine hmul.congr' <| Filter.Eventually.of_forall fun k ↦ ?_
    have hPk_pos : 0 < P k := hP_pos k
    exact div_mul_cancel₀ _ hPk_pos.ne'
  refine ⟨((⨅ k, ψ k) * ∏' i, (1 + δ i)) - 1, ?_⟩
  simpa using hφ_add_one.sub_const 1

/-- A nonnegative real sequence subject to affine one-step control by independently summable
nonnegative multiplicative and additive errors tends to zero if a subsequence tends to zero. -/
public theorem Real.tendsto_zero_of_subsequence_of_summable_affine_error
    {a u v : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hv_nonneg : ∀ n, 0 ≤ v n)
    (hrec : ∀ n, a (n + 1) ≤ (1 + u n) * a n + v n)
    (hu_sum : Summable u)
    (hv_sum : Summable v)
    (hsub : HasSubsequenceTendstoTo a 0) :
    Tendsto a atTop (nhds 0) := by
  let δ : ℕ → ℝ := fun k ↦ u k + v k
  have hδ_nonneg (k : ℕ) : 0 ≤ δ k := add_nonneg (hu_nonneg k) (hv_nonneg k)
  have hδrec (k : ℕ) : a (k + 1) ≤ (1 + δ k) * a k + δ k := by
    have hu_le : u k ≤ δ k := le_add_of_nonneg_right (hv_nonneg k)
    have hv_le : v k ≤ δ k := le_add_of_nonneg_left (hu_nonneg k)
    exact (hrec k).trans <| add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right hu_le 1) (ha_nonneg k)) hv_le
  obtain ⟨l, hl⟩ := Real.exists_tendsto_of_summable_affine_error
    ha_nonneg hδ_nonneg hδrec (hu_sum.add hv_sum)
  obtain ⟨σ, hσ, hσzero⟩ := hsub.exists_subseq_tendsto
  have heq : l = 0 := tendsto_nhds_unique (hl.comp hσ.tendsto_atTop) hσzero
  rwa [heq] at hl

/-- A nonnegative energy whose increases are bounded by summable nonnegative errors
tends to zero if it does so along a strictly monotone subsequence. -/
public theorem ADMM.ConvergenceProof.energy_tendsto_zero_of_subsequence {L R : ℕ → ℝ}
    (hL : ∀ k, 0 ≤ L k) (hR : ∀ k, 0 ≤ R k) (hRs : Summable R)
    (hstep : ∀ k, L (k + 1) ≤ L k + R k)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hsub : Tendsto (L ∘ σ) atTop (nhds 0)) : Tendsto L atTop (nhds 0) := by
  obtain ⟨l, hl⟩ := Real.exists_tendsto_of_add_summable_error hL hR hRs hstep
  have heq : l = 0 := tendsto_nhds_unique (hl.comp hσ.tendsto_atTop) hsub
  rwa [heq] at hl
