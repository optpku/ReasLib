/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations

/-!
# Active and inactive constraints

For constraints written as `0 ≤ c i f`, the active indices have zero slack and the inactive
indices have strictly positive slack. At a feasible point these sets are complementary. The
associated face is the subset of the feasible set on which every constraint active at the
reference point remains an equality, so it depends only on the reference point's active set.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

namespace ActiveSet

universe u v

variable {H : Type u} {ι : Type v}

/-- The active set of `c` at `f` consists of the indices where the constraint
value vanishes. -/
@[expose] def active (c : ι → H → ℝ) (f : H) : Set ι :=
  {i | c i f = 0}

/-- Membership in `active c f` is equivalent to vanishing of the corresponding
constraint value at `f`. -/
theorem mem_active (c : ι → H → ℝ) (f : H) (i : ι) :
    i ∈ active c f ↔ c i f = 0 := by
  -- Unfolding the set-builder reduces active-set membership to the defining equality.
  rfl

/-- The inactive set of `c` at `f` consists of the indices where the constraint
value is strictly positive. -/
@[expose] def inactive (c : ι → H → ℝ) (f : H) : Set ι :=
  {i | 0 < c i f}

/-- Membership in `inactive c f` is equivalent to strict positivity of the
corresponding constraint value at `f`. -/
theorem mem_inactive (c : ι → H → ℝ) (f : H) (i : ι) :
    i ∈ inactive c f ↔ 0 < c i f := by
  -- Unfolding the set-builder reduces inactive-set membership to the defining inequality.
  rfl

/-- Under pointwise feasibility, the inactive indices are exactly the complement
of the active indices. -/
theorem inactive_eq_compl_active (c : ι → H → ℝ) (f : H)
    (hfeas : ∀ i, 0 ≤ c i f) :
    inactive c f = (active c f)ᶜ := by
  ext i
  constructor
  · intro hi
    -- A strictly positive constraint value cannot vanish, so the index is outside the active set.
    rw [mem_inactive] at hi
    rw [Set.mem_compl_iff, mem_active]
    exact ne_of_gt hi
  · intro hi
    -- Feasibility upgrades nonvanishing to strict positivity, so the index is inactive.
    rw [Set.mem_compl_iff, mem_active] at hi
    rw [mem_inactive]
    exact lt_of_le_of_ne (hfeas i) (by simpa [eq_comm] using hi)

/-- The face associated with `f` consists of the points in the feasible set `C`
where all constraints active at `f` vanish. -/
@[expose] def face (C : Set H) (c : ι → H → ℝ) (f : H) : Set H :=
  {v | v ∈ C ∧ ∀ i ∈ active c f, c i v = 0}

/-- Membership in `face C c f` means feasible-set membership together with
vanishing on every active constraint at `f`. -/
theorem mem_face (C : Set H) (c : ι → H → ℝ) (f v : H) :
    v ∈ face C c f ↔ v ∈ C ∧ ∀ i ∈ active c f, c i v = 0 :=
  Iff.rfl

/-- Equal active sets determine the same associated face. -/
theorem face_eq_of_activeSet_eq (C : Set H) (c : ι → H → ℝ) {f g : H}
    (hfg : active c f = active c g) :
    face C c f = face C c g := by
  ext v
  simp [face, hfg]

end ActiveSet
