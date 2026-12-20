/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Defs
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic identities for proximal mappings

Multiplying a proximal objective by a positive scalar and adding a
finite constant preserves its minimizers. In particular, translating an
extended-real function by a finite constant preserves its proximal
mapping. For a finite constant function, the proximal mapping at any
base point is the singleton containing that point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- If two proximal objectives differ by multiplication by a positive scalar and addition of a
finite real constant, then they have the same proximal mapping. -/
public theorem prox_eq_of_proximal_objective_eq_pos_mul_add_const
    {f g : E → EReal} {x y : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ u : E,
      proximal_objective f x u =
        ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) :
    prox[f] x = prox[g] y := by
  have hscale_pos : 0 < ((a : ℝ) : EReal) := by
    exact_mod_cast ha
  have hscale_top : ((a : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hscale_bot : ((a : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hscale_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast ha.ne'
  ext u
  rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hu v
    have huv := hu v
    rw [hobj u, hobj v] at huv
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      ((EReal.addLECancellable_coe c).add_le_add_iff_right).mp huv
    have huv'' :
        ((((a : ℝ) : EReal) * proximal_objective g y u) / ((a : ℝ) : EReal)) ≤
          ((((a : ℝ) : EReal) * proximal_objective g y v) / ((a : ℝ) : EReal)) :=
      EReal.monotone_div_right_of_nonneg hscale_pos.le huv'
    rw [mul_comm (((a : ℝ) : EReal)) (proximal_objective g y u),
      mul_comm (((a : ℝ) : EReal)) (proximal_objective g y v)] at huv''
    rw [← EReal.mul_div_right, ← EReal.mul_div_right,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero] at huv''
    exact huv''
  · intro hu v
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      mul_le_mul_of_nonneg_left (hu v) hscale_pos.le
    have huv := ((EReal.addLECancellable_coe c).add_le_add_iff_right).mpr huv'
    calc
      proximal_objective f x u = (((a : ℝ) : EReal) * proximal_objective g y u) + (c : EReal) :=
        hobj u
      _ ≤ (((a : ℝ) : EReal) * proximal_objective g y v) + (c : EReal) := huv
      _ = proximal_objective f x v := (hobj v).symm

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- Adding a finite real constant to an extended-real-valued objective does not change its
proximal mapping. -/
@[simp] public theorem prox_add_const (f : E → EReal) (c : ℝ) :
    prox[fun y : E ↦ f y + (c : EReal)] = prox[f] := by
  funext x
  have hobjective (u : E) :
      proximal_objective (fun y : E ↦ f y + (c : EReal)) x u =
        ((1 : ℝ) : EReal) * proximal_objective f x u + (c : EReal) := by
    simp [proximal_objective, add_assoc, add_left_comm, add_comm]
  simpa using prox_eq_of_proximal_objective_eq_pos_mul_add_const zero_lt_one hobjective

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

-- Proof sketch: rewrite proximal membership for the zero function as global minimality of the
-- quadratic term. Evaluating at `x` forces the quadratic value at `u` to vanish, hence `u = x`;
-- conversely, the quadratic term is always nonnegative, so `x` is a minimizer.
/-- The proximal mapping of the zero function is the singleton containing the base point. -/
public theorem prox_zero_eq_singleton (x : E) :
    prox[0] x = {x} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro y
    have hy : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) := by
      positivity
    have hy' : (0 : EReal) ≤ ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      exact_mod_cast hy
    simpa [proximal_objective] using hy'
  · intro u hu
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
    have hux' : ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤ 0 := by
      simpa [proximal_objective] using hu x
    have hux : (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤ 0 := by
      exact_mod_cast hux'
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
      positivity
    have hnorm_sq : ‖u - x‖ ^ (2 : ℕ) = 0 := by
      have hquad : (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) = 0 := le_antisymm hux hnonneg
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq))

/-- The zero vector minimizes the proximal objective of any zero-scaled function at the origin. -/
public theorem zero_mem_prox_zero_smul (g : E → EReal) :
    (0 : E) ∈ prox[((0 : ℝ) : EReal) • g] 0 := by
  simp [prox_zero_eq_singleton]

-- Proof sketch: remove the additive constant from the objective via `prox_add_const`, then
-- apply the zero-function computation.
/-- The proximal mapping of a constant function with finite real value `c` at `x` is the
singleton `{x}`. Equivalently, the proximal operator of a finite constant function is the
identity map. -/
@[simp]
public theorem prox_const_eq_singleton (c : ℝ) (x : E) :
    prox[fun _ ↦ (c : EReal)] x = {x} := by
  calc
    prox[fun _ ↦ (c : EReal)] x = prox[0] x := by
      simpa using congrFun (prox_add_const (0 : E → EReal) c) x
    _ = {x} := prox_zero_eq_singleton x

end
