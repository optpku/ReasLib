/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.EReal
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fréchet subgradients for objectives taking positive infinity

For an objective into `WithTop ℝ`, the Fréchet subgradient condition for
its lift to `EReal` is equivalent to the lower support inequality in
`WithTop ℝ` at a finite point. Adding a real-valued function with a
gradient at that point translates the subdifferential by that gradient
in a complete real inner product space.
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace Subdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet lower support for a `WithTop` objective can be
tested in `WithTop ℝ` rather than `EReal`. -/
theorem mem_frechet_withTop_iff {σ : E → WithTop ℝ} {x v : E} :
    v ∈ frechet (WithBot.some ∘ σ) x ↔ σ x < ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
        σ x + ((⟪v, z - x⟫ - ε * ‖z - x‖ : ℝ) : WithTop ℝ) ≤ σ z := by
  -- The lift preserves order and addition and never takes the value `⊥`.
  rw [mem_frechet_iff]
  change ((σ x : WithBot (WithTop ℝ)) ≠ ⊥ ∧
      (σ x : WithBot (WithTop ℝ)) < ((⊤ : WithTop ℝ) : WithBot (WithTop ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
        (σ x : WithBot (WithTop ℝ)) +
          (((⟪v, z - x⟫ - ε * ‖z - x‖ : ℝ) : WithTop ℝ) : WithBot (WithTop ℝ)) ≤
          (σ z : WithBot (WithTop ℝ))) ↔ _
  simp only [WithBot.coe_lt_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact and_iff_right WithBot.coe_ne_bot

/-- A differentiable real perturbation changes a Fréchet
subgradient by adding its gradient. -/
private lemma mem_frechet_add_real [CompleteSpace E] {σ : E → WithTop ℝ}
    {h : E → ℝ} {d x v : E} (hd : HasGradientAt h d x)
    (hv : v ∈ frechet (WithBot.some ∘ σ) x) :
    d + v ∈ frechet (WithBot.some ∘ fun z ↦ σ z + (h z : WithTop ℝ)) x := by
  rw [mem_frechet_withTop_iff] at hv ⊢
  refine ⟨WithTop.add_lt_top.mpr ⟨hv.1, WithTop.coe_lt_top _⟩, ?_⟩
  intro ε hε
  -- Split the error budget between the support inequality and the derivative remainder.
  have hhalf : 0 < ε / 2 := half_pos hε
  have hrem := hd.hasFDerivAt.isLittleO.bound hhalf
  filter_upwards [hv.2 (ε / 2) hhalf, hrem] with z hz hr
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hr
  have hlower : h x + (⟪d, z - x⟫ - ε / 2 * ‖z - x‖) ≤ h z := by
    linarith [neg_le_of_abs_le hr]
  have hsplit :
      h x + (⟪d + v, z - x⟫ - ε * ‖z - x‖) =
        (⟪v, z - x⟫ - ε / 2 * ‖z - x‖) + (h x + (⟪d, z - x⟫ - ε / 2 * ‖z - x‖)) := by
    rw [inner_add_left]
    ring
  calc
    σ x + (h x : WithTop ℝ) + ↑(⟪d + v, z - x⟫ - ε * ‖z - x‖) =
        σ x + ↑(h x + (⟪d + v, z - x⟫ - ε * ‖z - x‖)) := by
          rw [WithTop.coe_add, add_assoc]
    _ = (σ x + ↑(⟪v, z - x⟫ - ε / 2 * ‖z - x‖)) +
        ↑(h x + (⟪d, z - x⟫ - ε / 2 * ‖z - x‖)) := by
          rw [hsplit, WithTop.coe_add, add_assoc]
    _ ≤ σ z + (h z : WithTop ℝ) := add_le_add hz (WithTop.coe_le_coe.mpr hlower)

/-- Fréchet subgradients of a smooth perturbation are
exactly the translates of the original Fréchet subgradients. -/
theorem mem_frechet_add_real_iff [CompleteSpace E] {σ : E → WithTop ℝ}
    {h : E → ℝ} {d x v : E} (hd : HasGradientAt h d x) :
    v ∈ frechet (WithBot.some ∘ fun z ↦ σ z + (h z : WithTop ℝ)) x ↔
      v - d ∈ frechet (WithBot.some ∘ σ) x := by
  constructor
  · -- Apply the addition rule to the negative perturbation to undo the shift.
    intro hv
    have hneg : HasGradientAt (fun z ↦ -h z) (-d) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hd.hasFDerivAt.neg
    have hcancel (z : E) : σ z + (h z : WithTop ℝ) + ((-h z : ℝ) : WithTop ℝ) = σ z := by
      rw [add_assoc, ← WithTop.coe_add, add_neg_cancel]
      simp only [WithTop.coe_zero, add_zero]
    simpa only [hcancel, neg_add_eq_sub] using mem_frechet_add_real hneg hv
  · -- Adding the gradient back recovers the candidate subgradient.
    intro hv
    simpa only [add_comm d, sub_add_cancel] using mem_frechet_add_real hd hv

end Subdifferential
