/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Umbra and penumbra of a set

The umbra slice from a base point consists of the extrapolations through
points of a set, with extrapolation parameter at least one. The umbra is
the intersection of the slices and the penumbra is their union. A convex
target set gives convex slices and a convex umbra. A convex set of base
points then gives a convex penumbra.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 3.
-/

@[expose] public section

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Set

/-- The umbra slice at `x` is the set of extrapolations from `x` through points of `C`
with real parameter at least one. -/
def umbraSlice (C : Set E) (x : E) : Set E :=
  ⋃ r ≥ (1 : ℝ), ({(1 - r) • x} : Set E) + r • C

/-- The umbra of `C` with respect to `S` consists of the points in every slice from a
basepoint in `S`. -/
def umbra (C S : Set E) : Set E :=
  ⋂ x ∈ S, umbraSlice C x

/-- The penumbra of `C` with respect to `S` consists of the points in some slice from a
basepoint in `S`. -/
def penumbra (C S : Set E) : Set E :=
  ⋃ x ∈ S, umbraSlice C x

/-- A point of the umbra slice at `x` is witnessed by a parameter at least one and a
point of `C` on the corresponding extrapolation. -/
theorem mem_umbraSlice_iff {C : Set E} {x u : E} :
    u ∈ umbraSlice C x ↔ ∃ r ≥ (1 : ℝ), ∃ c ∈ C, u = (1 - r) • x + r • c := by
  simp only [umbraSlice, mem_iUnion]
  constructor
  · rintro ⟨r, hr, hu⟩
    rcases mem_add.mp hu with ⟨a, ha, b, hb, hab⟩
    rcases mem_smul_set.mp hb with ⟨c, hc, rfl⟩
    rw [mem_singleton_iff.mp ha] at hab
    exact ⟨r, hr, c, hc, hab.symm⟩
  · rintro ⟨r, hr, c, hc, rfl⟩
    exact ⟨r, hr, mem_add.mpr ⟨_, mem_singleton _, _, smul_mem_smul_set hc, rfl⟩⟩

end Set

namespace Convex

/-- The umbra slice through a convex set `C` is convex for every basepoint `x`. -/
theorem umbraSlice {C : Set E} (hC : Convex ℝ C) (x : E) :
    Convex ℝ (Set.umbraSlice C x) := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  rcases Set.mem_umbraSlice_iff.mp hu with ⟨r1, hr1, c1, hc1, rfl⟩
  rcases Set.mem_umbraSlice_iff.mp hv with ⟨r2, hr2, c2, hc2, rfl⟩
  have ha' := mul_nonneg ha (sub_nonneg.mpr hr1)
  have hb' := mul_nonneg hb (sub_nonneg.mpr hr2)
  obtain ⟨c, hc, hcomb⟩ := hC.exists_mem_add_smul_eq hc1 hc2
    (mul_nonneg ha (zero_le_one.trans hr1)) (mul_nonneg hb (zero_le_one.trans hr2))
  refine Set.mem_umbraSlice_iff.mpr ⟨a * r1 + b * r2, by nlinarith, c, hc, ?_⟩
  rw [hcomb]
  have hbase : 1 - (a * r1 + b * r2) = a * (1 - r1) + b * (1 - r2) := by nlinarith
  rw [hbase]
  module

/-- The umbra of a convex set `C` with respect to any basepoint set `S` is convex. -/
theorem umbra {C S : Set E} (hC : Convex ℝ C) : Convex ℝ (Set.umbra C S) :=
  convex_iInter fun x => convex_iInter fun _ => hC.umbraSlice x

/-- The penumbra of `C` with respect to `S` is convex when both sets are convex. -/
theorem penumbra {C S : Set E} (hC : Convex ℝ C) (hS : Convex ℝ S) :
    Convex ℝ (Set.penumbra C S) := by
  rw [convex_iff_add_mem]
  simp only [Set.penumbra, Set.mem_iUnion, Set.mem_umbraSlice_iff]
  rintro u ⟨x1, hx1, r1, hr1, c1, hc1, rfl⟩ v ⟨x2, hx2, r2, hr2, c2, hc2, rfl⟩
    a b ha hb hab
  have ha' := mul_nonneg ha (sub_nonneg.mpr hr1)
  have hb' := mul_nonneg hb (sub_nonneg.mpr hr2)
  obtain ⟨c, hc, hcomb⟩ := hC.exists_mem_add_smul_eq hc1 hc2
    (mul_nonneg ha (zero_le_one.trans hr1)) (mul_nonneg hb (zero_le_one.trans hr2))
  -- When the basepoint weights both vanish, this chooses an existing basepoint.
  obtain ⟨x, hx, hbase⟩ := hS.exists_mem_add_smul_eq hx1 hx2 ha' hb'
  refine ⟨x, hx, a * r1 + b * r2, by nlinarith, c, hc, ?_⟩
  have hcoeff : 1 - (a * r1 + b * r2) = -(a * (r1 - 1) + b * (r2 - 1)) := by nlinarith
  rw [hcoeff, neg_smul, hbase, hcomb]
  module

end Convex
