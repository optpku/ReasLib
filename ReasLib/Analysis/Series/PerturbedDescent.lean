/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Series.Dissipation

/-!
# Descent with summable perturbations

For nonnegative sequences satisfying
`α (n + 1) + β n ≤ (1 + γ n) * α n + ε n`, summability of the
multiplicative errors `γ` and the additive errors `ε` implies that
`α` converges and `β` is summable. A discrete Gronwall bound
first controls `α`. Subtracting the accumulated perturbations then
produces a decreasing sequence bounded below, and telescoping bounds the
total descent.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 5.
-/

open Filter
open scoped BigOperators Topology NNReal

/-- The real correction at step `n` is the multiplicative perturbation `γ n * α n`
plus the additive error `ε n`. -/
private def perturbedDescentCorrection (α γ ε : ℕ → ℝ≥0) : ℕ → ℝ :=
  fun n ↦ (γ n : ℝ) * (α n : ℝ) + (ε n : ℝ)

/-- The corrected real sequence obtained by subtracting the accumulated
perturbations from `α`. -/
private def correctedPerturbedDescent (α γ ε : ℕ → ℝ≥0) : ℕ → ℝ :=
  fun n ↦ (α n : ℝ) - (∑ k ∈ Finset.range n, perturbedDescentCorrection α γ ε k)

/-- The perturbed recursion yields a finite-horizon Gronwall bound for
the real coercion of `α`. -/
private lemma perturbed_descent_gronwall_bound
    {α β γ ε : ℕ → ℝ≥0}
    (hrec : ∀ n : ℕ, α (n + 1) + β n ≤ (1 + γ n) * α n + ε n) :
    ∀ n : ℕ, (α n : ℝ) ≤ (∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) *
      ((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ)))
  | 0 => by
      -- At time `0`, the product is `1` and the perturbation sum is `0`.
      simp
  | n + 1 => by
      -- First drop the nonnegative `β n` term from the recursion.
      have hstep_nn : α (n + 1) ≤ (1 + γ n) * α n + ε n := by
        refine le_trans ?_ (hrec n)
        simp
      have hstep :
          (α (n + 1) : ℝ) ≤ (1 + (γ n : ℝ)) * (α n : ℝ) + (ε n : ℝ) := by
        exact_mod_cast hstep_nn
      have hprod_ge_one :
          1 ≤ (∏ i ∈ Finset.range (n + 1), (1 + (γ i : ℝ))) := by
        refine Finset.one_le_prod₀ ?_
        intro i hi
        have hγi_nonneg : 0 ≤ (γ i : ℝ) := by positivity
        linarith
      have hmul :
          (1 + (γ n : ℝ)) * (α n : ℝ) ≤
            ((∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) * (1 + (γ n : ℝ))) *
              ((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ))) := by
        have :=
          mul_le_mul_of_nonneg_left (perturbed_descent_gronwall_bound hrec n) (by positivity : 0 ≤ 1 + (γ n : ℝ))
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have hε :
          (ε n : ℝ) ≤
            ((∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) * (1 + (γ n : ℝ))) * (ε n : ℝ) := by
        have :=
          mul_le_mul_of_nonneg_right hprod_ge_one (by positivity : 0 ≤ (ε n : ℝ))
        simpa [Finset.prod_range_succ, mul_assoc, mul_left_comm, mul_comm] using this
      -- Absorb both pieces into the enlarged Gronwall factor and the enlarged perturbation sum.
      calc
        (α (n + 1) : ℝ) ≤ (1 + (γ n : ℝ)) * (α n : ℝ) + (ε n : ℝ) := hstep
        _ ≤
            ((∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) * (1 + (γ n : ℝ))) *
                ((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ))) +
              (((∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) * (1 + (γ n : ℝ))) * (ε n : ℝ)) := by
              exact add_le_add hmul hε
        _ =
            (∏ i ∈ Finset.range (n + 1), (1 + (γ i : ℝ))) *
              (((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ))) + (ε n : ℝ)) := by
              rw [Finset.prod_range_succ]
              ring
        _ =
            (∏ i ∈ Finset.range (n + 1), (1 + (γ i : ℝ))) *
              ((α 0 : ℝ) + (∑ i ∈ Finset.range (n + 1), (ε i : ℝ))) := by
              simp [Finset.sum_range_succ, add_assoc]

/-- Under the perturbed descent recursion, summability of `γ` and `ε` gives a uniform real bound on the
coercion of `α`. -/
private lemma alpha_coe_bounded
    {α β γ ε : ℕ → ℝ≥0} (hγ : Summable γ) (hε : Summable ε)
    (hrec : ∀ n : ℕ, α (n + 1) + β n ≤ (1 + γ n) * α n + ε n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (α n : ℝ) ≤ C := by
  let C : ℝ := Real.exp (∑' n, (γ n : ℝ)) * ((α 0 : ℝ) + ∑' n, (ε n : ℝ))
  refine ⟨C, by positivity, ?_⟩
  have hγreal : Summable (fun n ↦ (γ n : ℝ)) := (NNReal.summable_coe).2 hγ
  have hεreal : Summable (fun n ↦ (ε n : ℝ)) := (NNReal.summable_coe).2 hε
  intro n
  -- Compare the finite Gronwall bound with the infinite exponential and infinite perturbation sum.
  have hprod_le :
      (∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) ≤ Real.exp (∑' i, (γ i : ℝ)) := by
    calc
      (∏ i ∈ Finset.range n, (1 + (γ i : ℝ)))
          ≤ Real.exp (∑ i ∈ Finset.range n, (γ i : ℝ)) :=
            Real.prod_one_add_le_exp_sum (Finset.range n)
              (f := fun i ↦ (γ i : ℝ)) (fun i ↦ (γ i).coe_nonneg)
      _ ≤ Real.exp (∑' i, (γ i : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact hγreal.sum_le_tsum _ (fun _ _ ↦ by positivity)
  have hsum_le :
      ((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ))) ≤ (α 0 : ℝ) + ∑' i, (ε i : ℝ) := by
    exact add_le_add_right (hεreal.sum_le_tsum _ (fun _ _ ↦ by positivity)) _
  calc
    (α n : ℝ) ≤ (∏ i ∈ Finset.range n, (1 + (γ i : ℝ))) * ((α 0 : ℝ) + (∑ i ∈ Finset.range n, (ε i : ℝ))) :=
      perturbed_descent_gronwall_bound hrec n
    _ ≤ Real.exp (∑' i, (γ i : ℝ)) * ((α 0 : ℝ) + ∑' i, (ε i : ℝ)) := by
          exact mul_le_mul hprod_le hsum_le (by positivity) (by positivity)
    _ = C := by
          rfl

/-- The corrected sequence decreases by at least `β n` at each step. -/
private lemma corrected_descent_step
    {α β γ ε : ℕ → ℝ≥0}
    (hrec : ∀ n : ℕ, α (n + 1) + β n ≤ (1 + γ n) * α n + ε n) :
    ∀ n : ℕ,
      correctedPerturbedDescent α γ ε (n + 1) + (β n : ℝ) ≤ correctedPerturbedDescent α γ ε n := by
  intro n
  -- Expand the corrected sequence at consecutive indices and rewrite the recursion in `ℝ`.
  have hstep :
      (α (n + 1) : ℝ) + (β n : ℝ) ≤ (1 + (γ n : ℝ)) * (α n : ℝ) + (ε n : ℝ) := by
    exact_mod_cast hrec n
  dsimp [correctedPerturbedDescent, perturbedDescentCorrection]
  rw [Finset.sum_range_succ]
  nlinarith

-- Proof sketch: introduce the corrected sequence
-- `δ n = α n - ∑ k < n, (γ k * α k + ε k)` ∈ `ℝ`, show from the one-step inequality that `δ`
-- is decreasing and bounded below, hence convergent; the summability of `γ` and `ε` then yields
-- convergence of `α`, and summing the descent inequality bounds the partial sums of `β`.
/-- If nonnegative sequences `α` and `β` satisfy the perturbed descent recursion
`α (n + 1) + β n ≤ (1 + γ n) * α n + ε n` and the perturbation sequences `γ` and `ε` are
summable, then `α` converges in `ℝ≥0` and `β` is summable. -/
public theorem tendsto_and_summable_of_summable_perturbed_descent
    {α β γ ε : ℕ → ℝ≥0} (hγ : Summable γ) (hε : Summable ε)
    (hrec : ∀ n : ℕ, α (n + 1) + β n ≤ (1 + γ n) * α n + ε n) :
    (∃ l : ℝ≥0, Tendsto α atTop (𝓝 l)) ∧ Summable β := by
  -- First get the textbook uniform bound needed to dominate the correction term `γ n * α n`.
  rcases alpha_coe_bounded hγ hε hrec with ⟨C, hC_nonneg, hα_le_C⟩
  have hγreal : Summable (fun n ↦ (γ n : ℝ)) := (NNReal.summable_coe).2 hγ
  have hεreal : Summable (fun n ↦ (ε n : ℝ)) := (NNReal.summable_coe).2 hε
  have hγα_summable : Summable (fun n ↦ (γ n : ℝ) * (α n : ℝ)) := by
    -- The product term is dominated by the fixed bound `C` times the summable sequence `γ`.
    refine Summable.of_nonneg_of_le
      (fun n ↦ by positivity)
      (fun n ↦ ?_)
      (hγreal.mul_left C)
    have :=
      mul_le_mul_of_nonneg_left (hα_le_C n) (by positivity : 0 ≤ (γ n : ℝ))
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hζ_summable : Summable (perturbedDescentCorrection α γ ε) := by
    -- The full correction term is the sum of the dominated `γ * α` part and `ε`.
    change Summable (fun n ↦ (γ n : ℝ) * (α n : ℝ) + (ε n : ℝ))
    exact hγα_summable.add hεreal
  have hδ_succ :
      ∀ n : ℕ, correctedPerturbedDescent α γ ε (n + 1) ≤ correctedPerturbedDescent α γ ε n := by
    intro n
    -- Dropping the nonnegative `β n` term from the corrected descent step gives monotonicity.
    exact (le_add_of_nonneg_right (β n).coe_nonneg).trans (corrected_descent_step hrec n)
  have hδ_antitone : Antitone (correctedPerturbedDescent α γ ε) :=
    antitone_nat_of_succ_le hδ_succ
  have hδ_lower :
      ∀ n : ℕ,
        -(∑' k, perturbedDescentCorrection α γ ε k) ≤ correctedPerturbedDescent α γ ε n := by
    intro n
    -- The corrected sequence stays above the negative full correction sum because `α n ≥ 0`.
    have hpartial_le :
        ((∑ k ∈ Finset.range n, perturbedDescentCorrection α γ ε k)) ≤
          ∑' k, perturbedDescentCorrection α γ ε k := by
      exact hζ_summable.sum_le_tsum _ (fun _ _ ↦ by
        dsimp [perturbedDescentCorrection]
        positivity)
    dsimp [correctedPerturbedDescent]
    have hα_nonneg : 0 ≤ (α n : ℝ) := by positivity
    linarith
  have hδ_bddBelow : BddBelow (Set.range (correctedPerturbedDescent α γ ε)) := by
    -- The previous lower estimate gives a common lower bound for the entire corrected sequence.
    refine ⟨-(∑' k, perturbedDescentCorrection α γ ε k), ?_⟩
    rintro y ⟨n, rfl⟩
    exact hδ_lower n
  have hδ_tendsto :
      Tendsto (correctedPerturbedDescent α γ ε) atTop
        (𝓝 (⨅ n, correctedPerturbedDescent α γ ε n)) :=
    tendsto_atTop_ciInf hδ_antitone hδ_bddBelow
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, perturbedDescentCorrection α γ ε k) atTop
        (𝓝 (∑' k, perturbedDescentCorrection α γ ε k)) :=
    hζ_summable.hasSum.tendsto_sum_nat
  have hαreal_tendsto :
      Tendsto (fun n ↦ (α n : ℝ)) atTop
        (𝓝 ((⨅ n, correctedPerturbedDescent α γ ε n) +
          ∑' k, perturbedDescentCorrection α γ ε k)) := by
    -- Recover `α n` by adding back the convergent correction partial sums to `δ n`.
    convert hδ_tendsto.add hsum_tendsto using 1
    ext n
    simp [correctedPerturbedDescent]
  let lR : ℝ :=
    (⨅ n, correctedPerturbedDescent α γ ε n) + ∑' k, perturbedDescentCorrection α γ ε k
  have hlR_tendsto : Tendsto (fun n ↦ (α n : ℝ)) atTop (𝓝 lR) := by
    simpa [lR] using hαreal_tendsto
  rcases (NNReal.tendsto_coe' (m := α) (x := lR)).1 hlR_tendsto with ⟨hlR_nonneg, hα_tendsto⟩
  have hβ_partial :
      ∀ N : ℕ, (∑ k ∈ Finset.range N, (β k : ℝ)) ≤
        correctedPerturbedDescent α γ ε 0 - correctedPerturbedDescent α γ ε N :=
    fun N ↦ le_sub_iff_add_le.mpr (by
      simpa only [add_comm] using Real.add_sum_range_le_initial_of_descent
        (corrected_descent_step hrec) N)
  have hβ_partial_bdd :
      ∀ N : ℕ, (∑ k ∈ Finset.range N, (β k : ℝ)) ≤
        correctedPerturbedDescent α γ ε 0 - ⨅ n, correctedPerturbedDescent α γ ε n := by
    intro N
    exact le_trans (hβ_partial N)
      (sub_le_sub_left (hδ_antitone.le_of_tendsto hδ_tendsto N) _)
  have hβreal_summable : Summable (fun n ↦ (β n : ℝ)) := by
    -- The corrected descent drop gives a uniform bound on all partial sums of `β`.
    refine summable_of_sum_range_le (fun n ↦ by positivity) hβ_partial_bdd
  have hβ_summable : Summable β := (NNReal.summable_coe).1 hβreal_summable
  exact ⟨⟨⟨lR, hlR_nonneg⟩, hα_tendsto⟩, hβ_summable⟩
