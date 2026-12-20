/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CoordinateEnergy
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.FourierOperators
public import ReasLib.Analysis.Normed.Lp.TwoBlockFeedback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Bilateral signals of the causal zero state

With discount in `[0, 1)`, the causal zero state of a square-summable
two-block output extends coordinatewise by zero to bilateral Fourier
signals. The point rows recover the prescribed outputs, and the normal
rows recover the feedback residual `Gα y − y`, in both cases as zero
extensions to negative times.
-/

@[expose] public section

open scoped ENNReal

namespace ADMM.UnitCircle.Causal

/-- For `0 ≤ α < 1`, the bilateral Fourier state is the coordinatewise zero extension
of the causal zero state of a square-summable two-block output. -/
noncomputable def zeroStateSignals {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y : ℕ → BlockVector m) (hy : Memℓp y 2) (a : Fin m) : Fin 2 → Fourier.TimeSequence :=
  fun i ↦ coordinateLp (zeroState α y) (zeroState_memℓp hα0 hα1 y hy) i a

/-- The two symbol rows recover exactly the prescribed arbitrary `ℓ₂`
outputs of the actual causal realization. -/
theorem zeroStateSignals_point {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y : ℕ → BlockVector m) (hy : Memℓp y 2) (a : Fin m) (b : Fin 2) :
    Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) b = coordinateLp y hy b a := by
  apply lp.ext
  funext z
  cases z with
  | ofNat k =>
    fin_cases b
    · change Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) 0 (k : ℤ) =
        coordinateLp y hy 0 a (k : ℤ)
      rw [Fourier.pointSignal_first_apply, Fourier.difference_apply]
      simp only [zeroStateSignals, coordinateLp_nat, coordinateLp_delay_nat]
      have hv : y k 1 + (zeroStateMemory α y k -
          α • delay (zeroStateMemory α y) k) = y k 0 := by
        rw [zeroStateMemory_difference]
        module
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ (x a : ℂ)) hv
      simpa [zeroState, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hc
    · change Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) 1 (k : ℤ) =
        coordinateLp y hy 1 a (k : ℤ)
      rw [Fourier.pointSignal_second_apply]
      simp [zeroStateSignals, zeroState]
  | negSucc k =>
    change Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) b (-(k + 1 : ℤ)) =
      coordinateLp y hy b a (-(k + 1 : ℤ))
    fin_cases b
    · change Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) 0 (-(k + 1 : ℤ)) =
        coordinateLp y hy 0 a (-(k + 1 : ℤ))
      rw [Fourier.pointSignal_first_apply, Fourier.difference_apply]
      simp only [zeroStateSignals, coordinateLp_negSucc, coordinateLp_delay_negSucc,
        mul_zero, sub_zero, add_zero]
    · change Fourier.pointSignal α (zeroStateSignals hα0 hα1 y hy a) 1 (-(k + 1 : ℤ)) =
        coordinateLp y hy 1 a (-(k + 1 : ℤ))
      rw [Fourier.pointSignal_second_apply]
      simp only [zeroStateSignals, coordinateLp_negSucc]

/-- The two normal symbol rows of the bilateral zero state recover the coordinatewise
zero extension of the feedback residual `Gα y − y`. -/
theorem zeroStateSignals_normal {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (γ : ℝ) (y : ℕ → BlockVector m) (hy : Memℓp y 2) (a : Fin m) (b : Fin 2) :
    Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) b =
      coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) b a -
        coordinateLp y hy b a := by
  apply lp.ext
  funext z
  simp only [lp.coeFn_sub, Pi.sub_apply]
  cases z with
  | ofNat k =>
    fin_cases b
    · change Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) 0 (k : ℤ) =
        coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) 0 a (k : ℤ) -
          coordinateLp y hy 0 a (k : ℤ)
      rw [Fourier.normalSignal_first_apply, Fourier.difference_apply, Fourier.multiplierNormal_apply]
      simp only [zeroStateSignals, coordinateLp_nat, coordinateLp_delay_nat]
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ (x a : ℂ))
        (zeroStateMemory_normal_first α γ y k)
      simpa [zeroState, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg] using hc
    · change Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) 1 (k : ℤ) =
        coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) 1 a (k : ℤ) -
          coordinateLp y hy 1 a (k : ℤ)
      rw [Fourier.normalSignal_second_apply, Fourier.multiplierNormal_apply]
      simp only [zeroStateSignals, coordinateLp_nat, coordinateLp_delay_nat]
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ (x a : ℂ))
        (zeroStateMemory_multiplier α γ y k)
      simpa [zeroState, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hc
  | negSucc k =>
    change Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) b (-(k + 1 : ℤ)) =
      coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) b a
        (-(k + 1 : ℤ)) - coordinateLp y hy b a (-(k + 1 : ℤ))
    fin_cases b
    · change Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) 0 (-(k + 1 : ℤ)) =
        coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) 0 a
          (-(k + 1 : ℤ)) - coordinateLp y hy 0 a (-(k + 1 : ℤ))
      rw [Fourier.normalSignal_first_apply, Fourier.difference_apply, Fourier.multiplierNormal_apply]
      simp only [zeroStateSignals, coordinateLp_negSucc, coordinateLp_delay_negSucc,
        mul_zero, sub_zero, add_zero, neg_zero]
    · change Fourier.normalSignal α γ (zeroStateSignals hα0 hα1 y hy a) 1 (-(k + 1 : ℤ)) =
        coordinateLp (feedbackOperator α γ y) (feedbackOperator_memℓp hα0 hα1 γ y hy) 1 a
          (-(k + 1 : ℤ)) - coordinateLp y hy 1 a (-(k + 1 : ℤ))
      rw [Fourier.normalSignal_second_apply, Fourier.multiplierNormal_apply]
      simp only [zeroStateSignals, coordinateLp_negSucc, coordinateLp_delay_negSucc,
        mul_zero, sub_zero, add_zero]

end ADMM.UnitCircle.Causal
