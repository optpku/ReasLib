/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Identifying mass and stiffness in an undamped oscillator

A twice continuously differentiable displacement satisfies the oscillator
model at the observed times when mass times acceleration plus stiffness
times displacement equals the constant forcing. If the displacement and
acceleration at two observed times form an invertible two-by-two system,
the observed trajectory and forcing uniquely determine the stiffness and mass.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 6.
-/

public section

namespace UndampedOscillator

/-- `SolvesOn s x f0 k m` means that the displacement `x` is twice continuously
differentiable at each observed time in `s` and satisfies the undamped oscillator
equation with stiffness `k`, mass `m`, and constant forcing `f0` at each such time. -/
@[expose] def SolvesOn
    (s : Set ℝ) (x : ℝ → ℝ) (f0 k m : ℝ) : Prop :=
  (∀ t ∈ s, ContDiffAt ℝ 2 x t) ∧
    Set.EqOn (fun t ↦ m * iteratedDeriv 2 x t + k * x t) (fun _ ↦ f0) s

namespace SolvesOn

/-- A solution trajectory is twice continuously differentiable at each observed time. -/
theorem contDiffAt
    {s : Set ℝ} {x : ℝ → ℝ} {f0 k m : ℝ}
    (hsolve : SolvesOn s x f0 k m) {t : ℝ} (ht : t ∈ s) :
    ContDiffAt ℝ 2 x t :=
  hsolve.1 t ht

/-- At each observed time, mass times acceleration plus stiffness times displacement
equals the constant forcing. -/
theorem eq
    {s : Set ℝ} {x : ℝ → ℝ} {f0 k m : ℝ}
    (hsolve : SolvesOn s x f0 k m) {t : ℝ} (ht : t ∈ s) :
    m * iteratedDeriv 2 x t + k * x t = f0 :=
  hsolve.2 ht

end SolvesOn

/-- Two stiffness and mass pairs satisfying the undamped oscillator equation for
the same displacement and constant forcing on `s` coincide if displacement and
its second derivative have a nonzero two-by-two determinant at two times in `s`. -/
theorem params_unique
    (s : Set ℝ) (x : ℝ → ℝ) (f0 k₁ m₁ k₂ m₂ : ℝ)
    (hsolve₁ : SolvesOn s x f0 k₁ m₁)
    (hsolve₂ : SolvesOn s x f0 k₂ m₂)
    (h_nondegenerate : ∃ t₁ ∈ s, ∃ t₂ ∈ s,
      x t₁ * iteratedDeriv 2 x t₂ ≠ x t₂ * iteratedDeriv 2 x t₁) :
    (k₁, m₁) = (k₂, m₂) := by
  rcases h_nondegenerate with ⟨t₁, ht₁, t₂, ht₂, hdet⟩
  let d : ℝ → ℝ := iteratedDeriv 2 x
  have hEq₁ : m₁ * d t₁ + k₁ * x t₁ = m₂ * d t₁ + k₂ * x t₁ := by
    rw [show m₁ * d t₁ + k₁ * x t₁ = f0 from hsolve₁.eq ht₁]
    rw [show m₂ * d t₁ + k₂ * x t₁ = f0 from hsolve₂.eq ht₁]
  have hEq₂ : m₁ * d t₂ + k₁ * x t₂ = m₂ * d t₂ + k₂ * x t₂ := by
    rw [show m₁ * d t₂ + k₁ * x t₂ = f0 from hsolve₁.eq ht₂]
    rw [show m₂ * d t₂ + k₂ * x t₂ = f0 from hsolve₂.eq ht₂]
  have hsub₁ : (m₁ - m₂) * d t₁ + (k₁ - k₂) * x t₁ = 0 := by
    calc
      (m₁ - m₂) * d t₁ + (k₁ - k₂) * x t₁
          = (m₁ * d t₁ + k₁ * x t₁) - (m₂ * d t₁ + k₂ * x t₁) := by ring
      _ = 0 := sub_eq_zero.mpr hEq₁
  have hsub₂ : (m₁ - m₂) * d t₂ + (k₁ - k₂) * x t₂ = 0 := by
    calc
      (m₁ - m₂) * d t₂ + (k₁ - k₂) * x t₂
          = (m₁ * d t₂ + k₁ * x t₂) - (m₂ * d t₂ + k₂ * x t₂) := by ring
      _ = 0 := sub_eq_zero.mpr hEq₂
  have hk_mul : (k₁ - k₂) * (x t₁ * d t₂ - x t₂ * d t₁) = 0 := by
    calc
      (k₁ - k₂) * (x t₁ * d t₂ - x t₂ * d t₁)
          = ((m₁ - m₂) * d t₁ + (k₁ - k₂) * x t₁) * d t₂
              - ((m₁ - m₂) * d t₂ + (k₁ - k₂) * x t₂) * d t₁ := by ring_nf
      _ = 0 := by rw [hsub₁, hsub₂]; ring
  have hm_mul : (m₁ - m₂) * (d t₁ * x t₂ - d t₂ * x t₁) = 0 := by
    calc
      (m₁ - m₂) * (d t₁ * x t₂ - d t₂ * x t₁)
          = ((m₁ - m₂) * d t₁ + (k₁ - k₂) * x t₁) * x t₂
              - ((m₁ - m₂) * d t₂ + (k₁ - k₂) * x t₂) * x t₁ := by ring_nf
      _ = 0 := by rw [hsub₁, hsub₂]; ring
  have hk_zero : k₁ - k₂ = 0 := by
    apply (mul_eq_zero.mp hk_mul).resolve_right
    exact sub_ne_zero.mpr hdet
  have hm_zero : m₁ - m₂ = 0 := by
    apply (mul_eq_zero.mp hm_mul).resolve_right
    exact sub_ne_zero.mpr (by simpa [mul_comm] using hdet.symm)
  ext
  · exact sub_eq_zero.mp hk_zero
  · exact sub_eq_zero.mp hm_zero

end UndampedOscillator
