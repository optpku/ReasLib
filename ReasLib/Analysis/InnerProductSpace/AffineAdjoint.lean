/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
public import Mathlib.Tactic.FieldSimp

/-!
# Adjoint corrections for affine maps

For a continuous affine map whose linear part `A` satisfies
`AA† = α I` with `α > 0`, applying `α⁻¹ A†` to the target displacement
gives a correction that reaches the desired fiber. Its squared norm is
the squared norm of the target displacement divided by `α`.
Every displacement splits orthogonally into this correction and a
vector in the kernel of `A`, yielding a Pythagorean identity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section

noncomputable section

universe u v

open scoped InnerProduct Pointwise

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The scaled adjoint correction gives a right inverse for a continuous affine map whose linear
part composed with its adjoint is a positive scalar multiple of the identity. -/
lemma affine_correction_apply
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    φ (x + (α⁻¹ • φ.contLinear†) (z - φ x)) = z := by
  let c : V := (α⁻¹ • φ.contLinear†) (z - φ x)
  -- Evaluate the isotropy hypothesis on the displacement `z - φ x`.
  have happly : (φ.contLinear ∘L φ.contLinear†) (z - φ x) = α • (z - φ x) := by
    exact congrArg (fun T : W →L[ℝ] W => T (z - φ x)) hφ
  -- Rewrite `φ` on the affine section and then collapse the correction with `A A† = α I`.
  calc
    φ (x + c) = φ (c + x) := by rw [add_comm]
    _ = φ.contLinear c + φ x := by
          simpa [c] using φ.map_vadd x c
    _ = α⁻¹ • ((φ.contLinear ∘L φ.contLinear†) (z - φ x)) + φ x := by
          simp [c, ContinuousLinearMap.comp_apply]
    _ = α⁻¹ • (α • (z - φ x)) + φ x := by rw [happly]
    _ = (z - φ x) + φ x := by rw [inv_smul_smul₀ hα.ne']
    _ = z := sub_add_cancel z (φ x)

/-- The squared norm of the scaled adjoint correction equals the squared norm of its input
divided by the positive scalar in the coisometry equation. -/
lemma adjoint_correction_norm_sq
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (y : W) :
    ‖((α⁻¹ • φ.contLinear†) y)‖ ^ (2 : ℕ) = α⁻¹ * ‖y‖ ^ (2 : ℕ) := by
  let c : V := (((α⁻¹ : ℝ) • φ.contLinear†) y)
  -- Evaluate the isotropy identity on the chosen codomain vector.
  have happly : (φ.contLinear ∘L φ.contLinear†) y = α • y := by
    exact congrArg (fun T : W →L[ℝ] W => T y) hφ
  -- Convert the squared norm into an inner product and move the adjoint across.
  calc
    ‖((α⁻¹ • φ.contLinear†) y)‖ ^ (2 : ℕ) = ‖c‖ ^ (2 : ℕ) := by simp [c]
    _ = inner ℝ c c := by rw [real_inner_self_eq_norm_sq]
    _ = inner ℝ (((α⁻¹ : ℝ) • ((φ.contLinear†) y))) (((α⁻¹ : ℝ) • ((φ.contLinear†) y))) := by
          simp [c, smul_apply]
    _ = α⁻¹ * inner ℝ y y := by
          rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
          rw [show φ.contLinear ((φ.contLinear†) y) = α • y by
                simpa [ContinuousLinearMap.comp_apply] using happly]
          rw [real_inner_smul_right]
          field_simp [hα.ne']
    _ = α⁻¹ * ‖y‖ ^ (2 : ℕ) := by rw [real_inner_self_eq_norm_sq]

/-- An affine displacement splits orthogonally into its scaled adjoint correction and a
residual in the kernel of the linear part, giving a sum of squared norms. -/
lemma affine_fiber_norm_sq_split
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V) :
    ‖u - x‖ ^ (2 : ℕ) =
      ‖((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) +
        ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) := by
  let c : V := (((α⁻¹ • φ.contLinear†) (φ u - φ x)))
  let r : V := u - x - c
  have hcorrection :
      φ.contLinear c = φ u - φ x := by
    -- The correction part is the canonical section of the affine fiber.
    have happly : (φ.contLinear ∘L φ.contLinear†) (φ u - φ x) = α • (φ u - φ x) := by
      exact congrArg (fun T : W →L[ℝ] W => T (φ u - φ x)) hφ
    calc
      φ.contLinear c
          = α⁻¹ • ((φ.contLinear ∘L φ.contLinear†) (φ u - φ x)) := by
              simp [c, ContinuousLinearMap.comp_apply]
      _ = α⁻¹ • (α • (φ u - φ x)) := by rw [happly]
      _ = φ u - φ x := by rw [inv_smul_smul₀ hα.ne']
  have hr_ker : φ.contLinear r = 0 := by
    -- The residual lies in the kernel of the linear part of `φ`.
    calc
      φ.contLinear r
          = φ.contLinear (u - x) - φ.contLinear c := by
              simp [r, map_sub]
      _ = (φ u - φ x) - (φ u - φ x) := by
            rw [show φ.contLinear (u - x) = φ u - φ x by simpa using φ.linear_apply_vsub u x]
            rw [hcorrection]
      _ = 0 := sub_self (φ u - φ x)
  have horth : inner ℝ c r = 0 := by
    -- Orthogonality comes from moving the adjoint onto a kernel vector.
    calc
      inner ℝ c r
          = α⁻¹ * inner ℝ ((φ.contLinear†) (φ u - φ x)) r := by
              simp [c, real_inner_smul_left]
      _ = α⁻¹ * inner ℝ (φ u - φ x) (φ.contLinear r) := by
            rw [ContinuousLinearMap.adjoint_inner_left]
      _ = 0 := by rw [hr_ker]; simp
  have hdecomp : u - x = c + r := by
    -- This is the defining decomposition of the affine fiber.
    simp [r, c, sub_eq_add_neg, add_assoc, add_left_comm]
  -- Apply the real Pythagorean identity to the orthogonal decomposition.
  calc
    ‖u - x‖ ^ (2 : ℕ) = ‖c + r‖ ^ (2 : ℕ) := by rw [hdecomp]
    _ = ‖c‖ ^ (2 : ℕ) + 2 * inner ℝ c r + ‖r‖ ^ (2 : ℕ) :=
            norm_add_sq_real _ _
    _ = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by simp [horth]
    _ = ‖((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) +
          ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) := by
            simp [c, r]

end
