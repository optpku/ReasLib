/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolarSet.Volume
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The universal barrier as a logarithm of polar volume

The universal barrier on the interior of a set in a finite-dimensional real
inner product space is defined as a scalar multiple of the logarithm of its
normalized polar volume. Its ambient extension agrees with this formula
on the interior and is zero elsewhere. Along any line through an interior
point, the ambient extension agrees locally with the interior formula.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

/-- The intrinsic universal barrier on `interior Q` is the scaled logarithm
`x ↦ c₁ * log (V(x))` of the normalized polar volume. -/
@[expose] def universalBarrier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c₁ : ℝ) (Q : Set E) :
    interior Q → ℝ :=
  fun x ↦ c₁ * Real.log (universalBarrierVolume Q x)

/-- Evaluating the intrinsic universal barrier gives the scaled log-volume formula. -/
@[simp] theorem universalBarrier_eq_log_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c₁ : ℝ) (Q : Set E) (x : interior Q) :
    universalBarrier c₁ Q x =
      c₁ * Real.log (universalBarrierVolume Q x) := by
  simp [universalBarrier]

/-- The ambient universal barrier extends the intrinsic barrier by zero outside `interior Q`. -/
@[expose] def universalBarrierAmbient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c₁ : ℝ) (Q : Set E) :
    E → ℝ :=
  fun x ↦
    @dite ℝ (x ∈ interior Q) (Classical.propDecidable _)
      (fun hx ↦ universalBarrier c₁ Q ⟨x, hx⟩) (fun _ ↦ 0)

/-- At an interior point, the ambient barrier agrees with the intrinsic barrier. -/
@[simp] theorem universalBarrierAmbient_eq_universalBarrier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∈ interior Q) :
    universalBarrierAmbient c₁ Q x = universalBarrier c₁ Q ⟨x, hx⟩ := by
  simp [universalBarrierAmbient, hx]

/-- At an interior point, the ambient barrier equals the scaled logarithm of the polar volume. -/
@[simp] theorem universalBarrierAmbient_eq_log_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∈ interior Q) :
    universalBarrierAmbient c₁ Q x =
      c₁ * Real.log (universalBarrierVolume Q ⟨x, hx⟩) := by
  rw [universalBarrierAmbient_eq_universalBarrier hx, universalBarrier_eq_log_volume]

/-- Outside the interior, the ambient universal barrier is zero. -/
@[simp] theorem universalBarrierAmbient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∉ interior Q) :
    universalBarrierAmbient c₁ Q x = 0 := by
  simp [universalBarrierAmbient, hx]

/-- Along an affine line through an interior point of `Q`, the ambient universal barrier
agrees with the scaled polar log-volume for parameters sufficiently close to zero. -/
theorem universalBarrierAmbient_eventually_eq_log_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∈ interior Q) (u : E) :
    ∀ᶠ t : ℝ in nhds (0 : ℝ),
      ∃ hxt : x + t • u ∈ interior Q,
        universalBarrierAmbient c₁ Q (x + t • u) =
          c₁ * Real.log (universalBarrierVolume Q ⟨x + t • u, hxt⟩) := by
  filter_upwards [lineMap_eventually_mem_interior hx u] with t ht
  exact ⟨ht, universalBarrierAmbient_eq_log_volume ht⟩
