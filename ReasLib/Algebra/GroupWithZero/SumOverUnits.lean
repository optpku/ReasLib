/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators

/-- Split a sum over a finite group with zero into the zero term and the sum over units. -/
theorem Fintype.sum_eq_zero_add_sum_units {K V : Type*} [GroupWithZero K] [Fintype K]
    [DecidableEq K] [AddCommMonoid V] (f : K → V) :
    ∑ c, f c = f 0 + ∑ c : Kˣ, f c.val := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
  rfl
