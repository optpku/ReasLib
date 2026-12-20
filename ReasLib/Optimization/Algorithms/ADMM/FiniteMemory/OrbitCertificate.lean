/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.OrbitHistory
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.Storage
public import ReasLib.Optimization.Algorithms.ADMM.ReducedEnergy
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Applying finite-memory certificates to reduced ADMM orbits

Subgradient graph membership for the generated orbit pairs yields the
supporting inequalities required by a finite-memory certificate. With zero
subgradients at the reference origin, the tilted objective values and
directed interpolation gaps are nonnegative.

Certificate descent gives summability of the two-block objective merit and
of the squared multiplier increments. The storage lower bound and
monotonicity bound the reduced state uniformly, including the initial
indices before the first full history window.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

public section

open scoped BigOperators
open ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- Generated subgradient data above a zero KKT pair give nonnegative tilted
values in every finite-memory window. -/
theorem generatedValues_nonneg {m ℓ : ℕ} {γ : ℝ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) (k : ℕ) (b : Block) (j : Fin (ℓ + 1)) :
    0 ≤ generatedValues f η w k b j :=
  tiltedValue_nonneg (hzero b) (hgraph b (k + j.rev.val))

/-- When the origin and the generated pairs lie in the subgradient graph, the
current tilted value is bounded above by the normal–position pairing. -/
theorem generatedValues_current {m ℓ : ℕ} {γ : ℝ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) (k : ℕ) (b : Block) :
    generatedValues (ℓ := ℓ) f η w k b 0 ≤ ∑ a : Fin m,
      graphNormal γ b (fun i ↦ generatedHistory (ℓ := ℓ) η w k i a) 0 *
        graphPosition b (fun i ↦ generatedHistory (ℓ := ℓ) η w k i a) 0 := by
  simpa only [generatedValues, graphNormal_coordinate, graphPosition_coordinate,
    generatedHistory_normal, generatedHistory_position, sub_zero, dotProduct] using
    tiltedValue_le_pairing (hzero b) (hgraph b (k + (0 : Fin (ℓ + 1)).rev.val))

/-- Subgradient graph membership of the generated pairs bounds each directed
lag difference by the normal at its second endpoint paired with the position
difference. -/
theorem generatedValues_support {m ℓ : ℕ} {γ : ℝ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) (k : ℕ) (b : Block) (i j : Fin (ℓ + 1)) :
    generatedValues f η w k b j - generatedValues f η w k b i ≤ ∑ a : Fin m,
      graphNormal γ b (fun t ↦ generatedHistory (ℓ := ℓ) η w k t a) j *
        (graphPosition b (fun t ↦ generatedHistory (ℓ := ℓ) η w k t a) j -
          graphPosition b (fun t ↦ generatedHistory (ℓ := ℓ) η w k t a) i) := by
  simpa only [generatedValues, graphNormal_coordinate, graphPosition_coordinate,
    generatedHistory_normal, generatedHistory_position, sub_zero, dotProduct,
    Pi.sub_apply, Pi.zero_apply, sub_zero] using
    tiltedValue_support 0 0 (hgraph b (k + i.rev.val)) (hgraph b (k + j.rev.val))

/-- Subgradient graph membership at the generated pairs and the KKT origin
gives nonnegative directed interpolation gaps between any two predecessor
points, including when either endpoint is the origin. -/
theorem generatedValues_gap {m ℓ : ℕ} {γ : ℝ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) (k : ℕ) (b : Block) (i j : Option (Fin ℓ)) :
    0 ≤ predecessorValues (generatedValues f η w k) b i -
      predecessorValues (generatedValues f η w k) b j -
      ∑ a : Fin m,
        interpolationNormal γ b j (fun t ↦ generatedHistory (ℓ := ℓ) η w k (t.1.succ, t.2) a) *
          (interpolationPosition b i (fun t ↦ generatedHistory (ℓ := ℓ) η w k (t.1.succ, t.2) a) -
            interpolationPosition b j (fun t ↦ generatedHistory (ℓ := ℓ) η w k (t.1.succ, t.2) a)) := by
  have horigin : ∀ Z : (Fin (ℓ + 1) × Fin 2) → ℝ,
      interpolationPosition b none Z = 0 := fun _ ↦ rfl
  cases i with
  | none =>
    cases j with
    | none => simp [predecessorValues, interpolationNormal, interpolationPosition]
    | some j =>
      have h := tiltedValue_le_pairing (hzero b) (hgraph b (k + j.rev.val))
      simp only [sub_zero, dotProduct] at h
      simp only [predecessorValues, generatedValues, Fin.rev_succ, Fin.val_castSucc,
        generatedHistory_interpolationNormal, generatedHistory_interpolationPosition,
        horigin, zero_sub, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      linarith
  | some i =>
    cases j with
    | none =>
      simpa only [predecessorValues, generatedValues, Fin.rev_succ, Fin.val_castSucc,
        interpolationNormal, zero_mul, Finset.sum_const_zero, sub_zero] using
        tiltedValue_nonneg (hzero b) (hgraph b (k + i.rev.val))
    | some j =>
      have h := tiltedValue_support 0 0 (hgraph b (k + i.rev.val))
        (hgraph b (k + j.rev.val))
      simp only [sub_zero, dotProduct, Pi.sub_apply, Pi.zero_apply, sub_zero,
        mul_sub, Finset.sum_sub_distrib] at h
      simp only [predecessorValues, generatedValues, Fin.rev_succ, Fin.val_castSucc,
        generatedHistory_interpolationNormal, generatedHistory_interpolationPosition,
        mul_sub, Finset.sum_sub_distrib]
      linarith

/-- For a normalized reduced orbit whose generated pairs and origin lie in the
subgradient graphs, a valid certificate gives summability of both the
nonnegative two-block objective merit and the sum of squared residual
coordinates. -/
theorem generated_certificate_summable {m ℓ : ℕ} {γ : ℝ}
    (c : Certificate ℓ γ) (f : Block → (Fin m → ℝ) → EReal)
    (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) :
    Summable (fun k ↦ generatedValues (ℓ := ℓ) f η w k .F 0 +
      generatedValues (ℓ := ℓ) f η w k .J 0) ∧
    Summable (fun k ↦ ∑ a : Fin m,
      FiniteMemory.residual (fun i ↦ generatedHistory (ℓ := ℓ) η w k i a) 0 ^ 2) := by
  exact certificateSequence_summable c (generatedHistory η w) (generatedValues f η w)
    (generatedHistory_shift η w) (generatedValues_shift f η w)
    (generatedValues_nonneg f η w hzero hgraph)
    (generatedValues_gap f η w hzero hgraph)
    (generatedValues_current f η w hzero hgraph)
    (generatedValues_support f η w hgraph)

/-- A finite-memory certificate gives the actual multiplier residual square
summability, after restoring the harmless finite generated prefix. -/
theorem finiteMemory_residual_summable {m ℓ : ℕ} {γ : ℝ}
    (c : Certificate ℓ γ) (f : Block → (Fin m → ℝ) → EReal)
    (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) :
    Summable (fun k ↦ coordinateSquare (w (k + 1) - w k)) := by
  have hs := (generated_certificate_summable c f η w hzero hgraph).2
  apply (summable_nat_add_iff ℓ).1
  simpa only [residual_coordinate, generatedHistory_residual, Fin.rev_zero,
    Fin.val_last, coordinateSquare, dotProduct, Pi.sub_apply, pow_two] using hs

/-- The certificate lower bound and nonincreasing storage uniformly bound the
entire reduced state, including its finite initial prefix. -/
theorem finiteMemory_state_bounded {m ℓ : ℕ} {γ : ℝ}
    (c : Certificate ℓ γ) (f : Block → (Fin m → ℝ) → EReal)
    (η w : ℕ → Fin m → ℝ)
    (hzero : ∀ b, IsSubgradientAt (f b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (f b) (generatedNormal γ η w b k)
      (generatedPosition η w b k)) :
    ∃ C : ℝ, ∀ k, coordinateSquare (η k) + coordinateSquare (w k) ≤ C := by
  let Z := generatedHistory (ℓ := ℓ) η w
  let Φ := generatedValues (ℓ := ℓ) f η w
  let U := certificateSequenceStorage c Z Φ
  let S : ℕ → ℝ := fun k ↦ coordinateSquare (η k) + coordinateSquare (w k)
  have hS : ∀ k, 0 ≤ S k := fun k ↦ add_nonneg
    (coordinateSquare_nonneg _) (coordinateSquare_nonneg _)
  have hlower : ∀ k, c.zeta * S (k + ℓ) ≤ U k := by
    intro k
    have h := certificateSequence_lower c Z Φ (generatedValues_gap f η w hzero hgraph) k
    simpa [Z, Φ, U, S, generatedHistory, Fin.rev, coordinateSquare,
      dotProduct, pow_two, Finset.sum_add_distrib] using h
  have hmono : Antitone U := by
    apply antitone_nat_of_succ_le
    intro k
    have h := certificateSequence_descent c Z Φ (generatedHistory_shift η w)
      (generatedValues_shift f η w) (generatedValues_current f η w hzero hgraph)
      (generatedValues_support f η w hgraph) k
    have hm := mul_nonneg c.omega_pos.le (add_nonneg
      (generatedValues_nonneg (ℓ := ℓ) f η w hzero hgraph k .F 0)
      (generatedValues_nonneg (ℓ := ℓ) f η w hzero hgraph k .J 0))
    have hr : 0 ≤ c.epsilon * ∑ a : Fin m,
        FiniteMemory.residual (fun i ↦ Z k i a) 0 ^ 2 :=
      mul_nonneg c.epsilon_pos.le (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    change U (k + 1) ≤ U k
    dsimp only [U, Φ] at *
    linarith
  have htail : ∀ k, S (k + ℓ) ≤ U 0 / c.zeta := by
    intro k
    exact storage_coercive_bound c.zeta_pos hlower hmono k
  have hnonneg : 0 ≤ U 0 / c.zeta := (hS ℓ).trans (by simpa using htail 0)
  refine ⟨U 0 / c.zeta + ∑ j ∈ Finset.range ℓ, S j, ?_⟩
  intro k
  change S k ≤ _
  by_cases hk : k < ℓ
  · have hprefix : S k ≤ ∑ j ∈ Finset.range ℓ, S j :=
      Finset.single_le_sum (fun j _ ↦ hS j) (Finset.mem_range.mpr hk)
    linarith
  · have htail' : S k ≤ U 0 / c.zeta := by
      simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt hk)] using htail (k - ℓ)
    have hprefix : 0 ≤ ∑ j ∈ Finset.range ℓ, S j := Finset.sum_nonneg fun j _ ↦ hS j
    linarith

end ADMM.ConvergenceProof
