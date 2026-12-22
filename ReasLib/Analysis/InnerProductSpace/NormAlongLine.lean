/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasBook Team
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Norms along lines and rays

In a real inner product space, the norm of `x - t • y` is minimized at
`t = 0` on the nonnegative ray exactly when `⟪x, y⟫_ℝ ≤ 0`.
It suffices to check `t ∈ [0, 1]`. Orthogonality is equivalent to the
same minimality over all real scalars, or just on `[-1, 1]`.

For the ray `x + t • d`, a nonnegative pairing `⟪x, d⟫_ℝ` makes the norm
nondecreasing for `t ≥ 0`.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

universe u

open scoped InnerProductSpace

namespace InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The difference `‖x‖² - ‖2 • y - x‖²` for reflection about `y` equals
`4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2)`. -/
public theorem norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq
    (x y : H) :
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 = 4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x y, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Expand the quadratic defect of `‖x - α • y‖` into a scalar expression controlled by
`⟪x, y⟫_ℝ`. -/
private lemma norm_sub_smul_mul_self_sub_norm_mul_self (x y : H) (α : ℝ) :
    ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖ =
      α * (α * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ) := by
  -- Rewrite the norm defect using the standard real inner-product expansion.
  calc
    ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖
        = (‖x‖ * ‖x‖ - 2 * ⟪x, α • y⟫_ℝ + ‖α • y‖ * ‖α • y‖) - ‖x‖ * ‖x‖ := by
            rw [norm_sub_mul_self_real]
    _ = -2 * ⟪x, α • y⟫_ℝ + ‖α • y‖ * ‖α • y‖ := by ring
    _ = -2 * (α * ⟪x, y⟫_ℝ) + ‖α • y‖ * ‖α • y‖ := by
          rw [real_inner_smul_right]
    _ = -2 * (α * ⟪x, y⟫_ℝ) + (|α| * ‖y‖) * (|α| * ‖y‖) := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = -2 * (α * ⟪x, y⟫_ℝ) + (α * α) * (‖y‖ * ‖y‖) := by
          rw [show (|α| * ‖y‖) * (|α| * ‖y‖) = (|α| * |α|) * (‖y‖ * ‖y‖) by ring,
            abs_mul_abs_self]
    _ = α * (α * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ) := by ring

/-- If `α ↦ ‖x - α • y‖` is minimized at zero on `[0, 1]`, then the real inner product
of `x` and `y` is nonpositive. -/
private lemma inner_nonpos_of_norm_le_sub_smul_unitInterval (x y : H)
    (h : ∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖) :
    ⟪x, y⟫_ℝ ≤ 0 := by
  by_contra hxy
  have hxy_pos : 0 < ⟪x, y⟫_ℝ := lt_of_not_ge hxy
  let β : ℝ := ⟪x, y⟫_ℝ / (‖y‖ * ‖y‖ + 1)
  let α : ℝ := min 1 β
  have hden : 0 < ‖y‖ * ‖y‖ + 1 := by
    positivity
  have hβ_pos : 0 < β := by
    exact div_pos hxy_pos hden
  have hα_pos : 0 < α := by
    dsimp [α]
    exact (lt_min_iff.mpr ⟨zero_lt_one, hβ_pos⟩)
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_of_lt hα_pos, ?_⟩
    dsimp [α]
    exact min_le_left _ _
  -- Evaluate the interval hypothesis at a small positive scalar.
  have hα_norm : ‖x‖ ≤ ‖x - α • y‖ := h ⟨α, hα_mem⟩
  have hα_sq : ‖x‖ * ‖x‖ ≤ ‖x - α • y‖ * ‖x - α • y‖ :=
    mul_self_le_mul_self (norm_nonneg x) hα_norm
  have hdef_nonneg : 0 ≤ ‖x - α • y‖ * ‖x - α • y‖ - ‖x‖ * ‖x‖ := by
    nlinarith
  -- The special choice of `α` makes the quadratic defect strictly negative.
  have hβ_eq : β * (‖y‖ * ‖y‖ + 1) = ⟪x, y⟫_ℝ :=
    div_mul_cancel₀ _ hden.ne'
  have hnorm_sq_nonneg : 0 ≤ ‖y‖ * ‖y‖ := by
    positivity
  have hβ_lt : β * (‖y‖ * ‖y‖) < ⟪x, y⟫_ℝ := by
    nlinarith [hβ_eq, hβ_pos]
  have hα_le_β : α ≤ β := by
    dsimp [α]
    exact min_le_right _ _
  have hα_lt : α * (‖y‖ * ‖y‖) < ⟪x, y⟫_ℝ := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα_le_β hnorm_sq_nonneg) hβ_lt
  have hfactor_neg : α * (α * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ) < 0 := by
    have : α * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ < 0 := by
      nlinarith [hα_lt, hxy_pos]
    exact mul_neg_of_pos_of_neg hα_pos this
  rw [norm_sub_smul_mul_self_sub_norm_mul_self] at hdef_nonneg
  linarith

/-- The real inner product of `x` and `y` is nonpositive exactly when
`α ↦ ‖x - α • y‖` is minimized at zero over the nonnegative reals. -/
public theorem inner_nonpos_iff_norm_le_sub_nnreal_smul (x y : H) :
    ⟪x, y⟫_ℝ ≤ 0 ↔ ∀ α : NNReal, ‖x‖ ≤ ‖x - (α : ℝ) • y‖ := by
  constructor
  · intro hxy α
    have hα_nonneg : 0 ≤ (α : ℝ) := α.2
    have hy_sq_nonneg : 0 ≤ ‖y‖ * ‖y‖ := by
      positivity
    have hterm_nonneg : 0 ≤ (α : ℝ) * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ := by
      have hmul := mul_nonneg hα_nonneg hy_sq_nonneg
      linarith
    have hfactor_nonneg : 0 ≤ (α : ℝ) * ((α : ℝ) * (‖y‖ * ‖y‖) - 2 * ⟪x, y⟫_ℝ) := by
      exact mul_nonneg hα_nonneg hterm_nonneg
    -- Nonnegativity of the defect gives the norm inequality after squaring.
    have hsq : ‖x‖ * ‖x‖ ≤ ‖x - (α : ℝ) • y‖ * ‖x - (α : ℝ) • y‖ := by
      nlinarith [norm_sub_smul_mul_self_sub_norm_mul_self x y (α : ℝ), hfactor_nonneg]
    have hsq' : ‖x‖ ^ 2 ≤ ‖x - (α : ℝ) • y‖ ^ 2 := by
      simpa [sq] using hsq
    exact le_of_sq_le_sq hsq' (norm_nonneg _)
  · intro h
    exact inner_nonpos_of_norm_le_sub_smul_unitInterval x y fun α ↦ h ⟨α, α.2.1⟩

/-- The real inner product of `x` and `y` is nonpositive exactly when
`α ↦ ‖x - α • y‖` is minimized at zero on `[0, 1]`. -/
public theorem inner_nonpos_iff_norm_le_sub_smul_unitInterval (x y : H) :
    ⟪x, y⟫_ℝ ≤ 0 ↔ ∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖ := by
  constructor
  · intro hxy α
    exact (inner_nonpos_iff_norm_le_sub_nnreal_smul x y).mp hxy ⟨α, α.2.1⟩
  · exact inner_nonpos_of_norm_le_sub_smul_unitInterval x y

/-- Nonpositivity of the real inner product is equivalent to minimality of `‖x - α • y‖`
at zero over the nonnegative reals and to minimality at zero on `[0, 1]`. -/
public theorem inner_nonpos_sub_smul_tfae (x y : H) :
    List.TFAE
      [⟪x, y⟫_ℝ ≤ 0,
        (∀ α : NNReal, ‖x‖ ≤ ‖x - (α : ℝ) • y‖),
        (∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖)] := by
  tfae_have 1 ↔ 2 := inner_nonpos_iff_norm_le_sub_nnreal_smul x y
  tfae_have 1 ↔ 3 := inner_nonpos_iff_norm_le_sub_smul_unitInterval x y
  tfae_finish

/-- If `α ↦ ‖x - α • y‖` is minimized at zero on `[-1, 1]`, then the real inner product
of `x` and `y` vanishes. -/
private lemma inner_eq_zero_of_norm_le_sub_smul_symmetricUnitInterval (x y : H)
    (h : ∀ α : Set.Icc (-1 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖) :
    ⟪x, y⟫_ℝ = 0 := by
  -- First restrict the symmetric interval hypothesis to `[0,1]`.
  have hy : ∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖ := fun α ↦
    h ⟨(α : ℝ), by constructor <;> linarith [α.2.1, α.2.2]⟩
  have hnonpos : ⟪x, y⟫_ℝ ≤ 0 := by
    exact (inner_nonpos_iff_norm_le_sub_smul_unitInterval x y).mpr hy
  -- Test the hypothesis at `-α` to obtain the one-sided comparison for `-y`.
  have hneg_interval : ∀ α : Set.Icc (0 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • (-y)‖ := fun α ↦ by
    have hmem : (-(α : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · linarith [α.2.2]
      · linarith [α.2.1]
    have hα : ‖x‖ ≤ ‖x - (-(α : ℝ)) • y‖ := h ⟨-(α : ℝ), hmem⟩
    simpa [sub_eq_add_neg, smul_neg, add_comm, add_left_comm, add_assoc] using hα
  have hneg_nonpos : ⟪x, -y⟫_ℝ ≤ 0 := by
    exact (inner_nonpos_iff_norm_le_sub_smul_unitInterval x (-y)).mpr hneg_interval
  have hnonneg : 0 ≤ ⟪x, y⟫_ℝ := by
    simpa [inner_neg_right] using hneg_nonpos
  exact le_antisymm hnonpos hnonneg

-- Proof sketch: if `⟪x, y⟫_ℝ = 0`, then `norm_sub_sq_eq_norm_sq_add_norm_sq_real` applied to
-- `x` and `α • y` gives the required inequality for every `α : ℝ`. Conversely, the hypothesis on
-- `α ∈ [-1,1]` gives the one-sided comparison on `[0,1]` for both `y` and `-y`, yielding
-- `⟪x, y⟫_ℝ ≤ 0` and `-⟪x, y⟫_ℝ ≤ 0`, hence equality.
/-- The real inner product of `x` and `y` is zero exactly when
`α ↦ ‖x - α • y‖` is minimized at zero over all real scalars. -/
public theorem inner_eq_zero_iff_norm_le_sub_smul (x y : H) :
    ⟪x, y⟫_ℝ = 0 ↔ ∀ α : ℝ, ‖x‖ ≤ ‖x - α • y‖ := by
  constructor
  · intro hxy α
    have horth : ⟪x, α • y⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hxy, mul_zero]
    have hpyth : ‖x - α • y‖ * ‖x - α • y‖ = ‖x‖ * ‖x‖ + ‖α • y‖ * ‖α • y‖ :=
      norm_sub_sq_eq_norm_sq_add_norm_sq_real horth
    -- Orthogonality turns the defect into a nonnegative square term.
    have hsq : ‖x‖ * ‖x‖ ≤ ‖x - α • y‖ * ‖x - α • y‖ := by
      nlinarith [hpyth, norm_nonneg (α • y)]
    have hsq' : ‖x‖ ^ 2 ≤ ‖x - α • y‖ ^ 2 := by
      simpa [sq] using hsq
    exact le_of_sq_le_sq hsq' (norm_nonneg _)
  · intro h
    exact inner_eq_zero_of_norm_le_sub_smul_symmetricUnitInterval x y fun α ↦ h α

/-- The real inner product of `x` and `y` is zero exactly when
`α ↦ ‖x - α • y‖` is minimized at zero on `[-1, 1]`. -/
public theorem inner_eq_zero_iff_norm_le_sub_smul_symmetricUnitInterval (x y : H) :
    ⟪x, y⟫_ℝ = 0 ↔ ∀ α : Set.Icc (-1 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖ := by
  constructor
  · intro hxy α
    exact (inner_eq_zero_iff_norm_le_sub_smul x y).mp hxy α
  · exact inner_eq_zero_of_norm_le_sub_smul_symmetricUnitInterval x y

/-- Orthogonality is equivalent to minimality of `‖x - α • y‖` at zero over all real
scalars and to minimality at zero on `[-1, 1]`. -/
public theorem inner_eq_zero_sub_smul_tfae (x y : H) :
    List.TFAE
      [⟪x, y⟫_ℝ = 0,
        (∀ α : ℝ, ‖x‖ ≤ ‖x - α • y‖),
        (∀ α : Set.Icc (-1 : ℝ) 1, ‖x‖ ≤ ‖x - (α : ℝ) • y‖)] := by
  tfae_have 1 ↔ 2 := inner_eq_zero_iff_norm_le_sub_smul x y
  tfae_have 1 ↔ 3 := inner_eq_zero_iff_norm_le_sub_smul_symmetricUnitInterval x y
  tfae_finish

/-- In a real inner product space, if the direction `d` has nonnegative inner product with
the base point `x`, then the norm along the ray `x + t • d` is nondecreasing for `t ≥ 0`. -/
public theorem norm_add_smul_monotoneOn_of_inner_nonneg {x d : H}
    (hxd : 0 ≤ ⟪x, d⟫_ℝ) :
    MonotoneOn (fun t : ℝ ↦ ‖x + t • d‖) (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have ha₀ : 0 ≤ a := ha
  have hb₀ : 0 ≤ b := hb
  have hslope : 0 ≤ 2 * ⟪x, d⟫_ℝ + (a + b) * ‖d‖ ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) hxd)
      (mul_nonneg (add_nonneg ha₀ hb₀) (sq_nonneg _))
  have hsq : ‖x + a • d‖ ^ 2 ≤ ‖x + b • d‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha₀, Real.norm_of_nonneg hb₀]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hslope]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end InnerProductSpace
