/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Geometry.Convex.Conic
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Bounded cones and linear functionals

A bounded cone of real coordinate vectors is the singleton containing zero. If a dot
product functional is bounded above on a cone, it is nonpositive throughout the cone,
and its supremum on a nonempty cone is zero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 11.
-/

public section

/-- A bounded cone in `ℝ^n` consists of the zero vector alone. -/
theorem Conic.IsCone.eq_singleton_zero_of_isBounded
    {n : ℕ} {C : Set (Fin n → ℝ)} [Conic.IsCone ℝ C] (hC : Bornology.IsBounded C) :
    C = {0} := by
  have hzero : (0 : Fin n → ℝ) ∈ C := Conic.IsCone.zero_mem (R := ℝ)
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  have hR_nonneg : 0 ≤ R := by simpa using hR 0 hzero
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    -- A nonzero vector can be scaled past the bound.
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have ht_nonneg : 0 ≤ R / ‖x‖ + 1 :=
      add_nonneg (div_nonneg hR_nonneg hx_norm_pos.le) zero_le_one
    have htx_mem : ((R / ‖x‖ + 1) • x) ∈ C :=
      Conic.IsCone.smul_mem' (R := ℝ) hx ht_nonneg
    have htx_bound := hR _ htx_mem
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg, add_mul, one_mul,
      div_mul_cancel₀ _ hx_norm_pos.ne'] at htx_bound
    exact (not_le_of_gt (lt_add_of_pos_right R hx_norm_pos)) htx_bound
  · rintro rfl
    exact hzero
