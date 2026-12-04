module

public import ReasLib.Optimization.Algorithms.ADMM.ReducedEnergy
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.OrbitHistory
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Boundedness and residual summability for the reduced ADMM orbit

Subgradient monotonicity against the origin makes the sum of the two block
pairings nonnegative. For any positive relaxation, this sign condition
and square summability of the multiplier differences give a uniform
coordinate bound for both reduced states.

For relaxation in `(0, 3/2)`, monotonicity between successive second-block
graph points also gives descent of the energy augmented by a residual term.
This yields square-summable residuals and bounded states from the
subgradient graph conditions.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

public section

open scoped BigOperators
open ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- For relaxation in `(0, 3/2)`, the classical energy gives square-summable
residuals and a uniform coordinate bound on both states of the normalized
trajectory. Each block has zero as a subgradient at the origin, and all
generated normal-position pairs belong to its subgradient graph. -/
theorem classical_residual_summable_bounded {m : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hγupper : γ < 3 / 2)
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) :
    Summable (fun k ↦ coordinateSquare (w (k + 1) - w k)) ∧
      ∃ C : ℝ, ∀ k, coordinateSquare (η k) + coordinateSquare (w k) ≤ C := by
  let r := fun k ↦ w (k + 1) - w k
  let E := fun k ↦ γ ^ 2 * coordinateSquare (w k) + γ * coordinateSquare (η k)
  let V := fun k ↦ E (k + 1) + γ * |γ - 1| * coordinateSquare (r k)
  have hdpos : 0 < γ * (1 - |γ - 1|) := by
    apply mul_pos hγ
    rw [sub_pos, abs_lt]
    constructor <;> linarith
  have hrpos : 0 < γ * (2 - γ - |γ - 1|) := by
    apply mul_pos hγ
    rw [sub_pos, abs_lt]
    constructor <;> linarith
  have hpair (k : ℕ) : 0 ≤
      dotProduct (η k - γ • w k - (η (k + 1) + r k)) (η (k + 1) + r k) +
        dotProduct (γ • w k + r k) (η (k + 1)) := by
    have hf := subgradient_monotone (hgraph .F k) (hzero .F)
    have hj := subgradient_monotone (hgraph .J k) (hzero .J)
    simpa only [sub_zero, generatedNormal, generatedPosition, r] using add_nonneg hf hj
  have hadj (k : ℕ) : 0 ≤ dotProduct (η (k + 1 + 1) - η (k + 1))
      (r (k + 1) + (γ - 1) • r k) := by
    have h := subgradient_monotone (hgraph .J (k + 1)) (hgraph .J k)
    have hnormal : generatedNormal γ η w .J (k + 1) - generatedNormal γ η w .J k =
        r (k + 1) + (γ - 1) • r k := by
      dsimp [generatedNormal, r]
      module
    rw [hnormal, dotProduct_comm] at h
    exact h
  have hE (k : ℕ) : 0 ≤ E k := by
    exact add_nonneg (mul_nonneg (sq_nonneg _) (coordinateSquare_nonneg _))
      (mul_nonneg hγ.le (coordinateSquare_nonneg _))
  have hV (k : ℕ) : 0 ≤ V k :=
    add_nonneg (hE _) (mul_nonneg (mul_nonneg hγ.le (abs_nonneg _)) (coordinateSquare_nonneg _))
  have hstep (k : ℕ) : V (k + 1) +
      (γ * (1 - |γ - 1|)) * coordinateSquare (η (k + 1 + 1) - η (k + 1)) +
      (γ * (2 - γ - |γ - 1|)) * coordinateSquare (r (k + 1)) ≤ V k :=
    classical_energy_step hγ.le _ _ _ _ _ (hpair (k + 1)) (hadj k)
  have hs := storage_two_dissipations_summable hdpos hrpos hV
    (fun _ ↦ coordinateSquare_nonneg _) (fun _ ↦ coordinateSquare_nonneg _) hstep
  have hr : Summable (fun k ↦ coordinateSquare (r k)) :=
    (summable_nat_add_iff 1).mp hs.2
  have hmono : Antitone V := by
    apply antitone_nat_of_succ_le
    intro k
    linarith [hstep k,
      mul_nonneg hdpos.le (coordinateSquare_nonneg (η (k + 1 + 1) - η (k + 1))),
      mul_nonneg hrpos.le (coordinateSquare_nonneg (r (k + 1)))]
  have hEb (k : ℕ) : E k ≤ max (E 0) (V 0) := by
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      have hEV : E (k + 1) ≤ V k :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hγ.le (abs_nonneg _))
          (coordinateSquare_nonneg _))
      exact hEV.trans ((hmono (Nat.zero_le k)).trans (le_max_right _ _))
  refine ⟨hr, max (E 0) (V 0) / γ + max (E 0) (V 0) / γ ^ 2, ?_⟩
  intro k
  have hη : coordinateSquare (η k) ≤ max (E 0) (V 0) / γ := by
    apply (le_div_iff₀ hγ).2
    have hb := hEb k
    dsimp [E] at hb
    nlinarith [mul_nonneg (sq_nonneg γ) (coordinateSquare_nonneg (w k))]
  have hw : coordinateSquare (w k) ≤ max (E 0) (V 0) / γ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).2
    have hb := hEb k
    dsimp [E] at hb
    nlinarith [mul_nonneg hγ.le (coordinateSquare_nonneg (η k))]
  exact add_le_add hη hw

/-- If the generated pairs and the KKT origin lie in their respective
subgradient graphs, the sum of the two generated normal-position dot
products is nonnegative by monotonicity. -/
theorem generated_pairing_nonneg {m : ℕ} {γ : ℝ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) (k : ℕ) :
    0 ≤ dotProduct (generatedNormal γ η w .F k) (generatedPosition η w .F k) +
      dotProduct (generatedNormal γ η w .J k) (generatedPosition η w .J k) := by
  have hF := subgradient_monotone (hgraph .F k) (hzero .F)
  have hJ := subgradient_monotone (hgraph .J k) (hzero .J)
  simpa only [sub_zero] using add_nonneg hF hJ

/-- For a positive step parameter, square summability of the true multiplier
differences gives a uniform bound on the sum of the coordinate squares of the
two normalized states. Each block's subgradient graph contains the origin and
all its generated normal-position pairs. The estimate uses the reduced energy
identity and graph monotonicity at the KKT origin. -/
theorem reduced_state_bounded_of_residual_summable {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k))
    (hres : Summable (fun k ↦ coordinateSquare (w (k + 1) - w k))) :
    ∃ C : ℝ, ∀ k, coordinateSquare (η k) + coordinateSquare (w k) ≤ C := by
  let E : ℕ → ℝ := fun k ↦ γ ^ 2 * coordinateSquare (w k) + γ * coordinateSquare (η k)
  let R : ℕ → ℝ := fun k ↦ γ ^ 2 * coordinateSquare (w (k + 1) - w k)
  have hR : ∀ k, 0 ≤ R k := fun k ↦
    mul_nonneg (sq_nonneg _) (coordinateSquare_nonneg _)
  have hsR : Summable R := hres.mul_left (γ ^ 2)
  have hpair := generated_pairing_nonneg f η w hzero hgraph
  have hstep : ∀ k, E (k + 1) ≤ E k + R k := by
    intro k
    have he := reduced_energy_descent hγ.le (η k) (η (k + 1)) (w k) (w (k + 1))
    have hp := mul_nonneg (show 0 ≤ 2 * γ from mul_nonneg (by norm_num) hγ.le) (hpair k)
    have hd := mul_nonneg (show 0 ≤ γ / 2 from div_nonneg hγ.le (by norm_num))
      (coordinateSquare_nonneg (η (k + 1) - η k))
    change 0 ≤ 2 * γ * _ at hp
    dsimp only [generatedNormal, generatedPosition] at hp
    dsimp only [E, R]
    linarith
  have hfinite : ∀ k, E k ≤ E 0 + ∑ j ∈ Finset.range k, R j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep k]
  let C : ℝ := E 0 + ∑' k, R k
  have hbound : ∀ k, E k ≤ C := by
    intro k
    exact (hfinite k).trans (add_le_add le_rfl
      (hsR.sum_le_tsum (Finset.range k) (fun i _ ↦ hR i)))
  refine ⟨C / γ + C / γ ^ 2, ?_⟩
  intro k
  have hη : coordinateSquare (η k) ≤ C / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hw := mul_nonneg (sq_nonneg γ) (coordinateSquare_nonneg (w k))
    have hb := hbound k
    dsimp only [E] at hb
    nlinarith
  have hw : coordinateSquare (w k) ≤ C / γ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
    have hη := mul_nonneg hγ.le (coordinateSquare_nonneg (η k))
    have hb := hbound k
    dsimp only [E] at hb
    nlinarith
  exact add_le_add hη hw

end ADMM.ConvergenceProof
