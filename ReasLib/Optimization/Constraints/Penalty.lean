/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Continuous penalty functions for sets

A penalty function for a set is a continuous nonnegative real-valued
function whose zero set is exactly that set. Consequently the function is
strictly positive off the set, and the set is closed.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Section 1.10.
-/

public section

open Set

universe u

variable {E : Type u} [TopologicalSpace E]

/-- A continuous real-valued map `Phi` on a topological space is a penalty function for `F` if
it is globally nonnegative and its zero locus is exactly `F`. Thus `Phi` is strictly positive
on the complement of `F`, and `F` is closed by continuity. -/
class IsPenaltyFunction (F : Set E) (Phi : C(E, ℝ)) : Prop where
  nonneg (x : E) : 0 ≤ Phi x
  zeroSet_eq : F = Phi ⁻¹' ({0} : Set ℝ)

namespace IsPenaltyFunction

variable {F : Set E} {Phi : C(E, ℝ)}

/-- A penalty function vanishes exactly on the underlying set. -/
theorem mem_iff_eq_zero (hPhi : IsPenaltyFunction F Phi) {x : E} :
    x ∈ F ↔ Phi x = 0 := by
  rw [hPhi.zeroSet_eq]
  simp

/-- The defining zero-locus condition can also be read in the codomain-to-domain direction. -/
theorem eq_zero_iff_mem (hPhi : IsPenaltyFunction F Phi) {x : E} :
    Phi x = 0 ↔ x ∈ F := by
  simpa using hPhi.mem_iff_eq_zero.symm

/-- A penalty function vanishes on the underlying set. -/
theorem eqOn_zero (hPhi : IsPenaltyFunction F Phi) : EqOn Phi 0 F := by
  intro x hx
  simpa using hPhi.mem_iff_eq_zero.mp hx

/-- A penalty function is strictly positive on the complement of its zero set. -/
theorem pos_of_notMem (hPhi : IsPenaltyFunction F Phi) {x : E} (hx : x ∉ F) :
    0 < Phi x := by
  have hne : Phi x ≠ 0 := by
    intro hx0
    exact hx (hPhi.mem_iff_eq_zero.mpr hx0)
  exact lt_of_le_of_ne (hPhi.nonneg x) (by simpa [eq_comm] using hne)

/-- The zero set of a penalty function is closed, so the underlying set is automatically closed. -/
theorem isClosed (hPhi : IsPenaltyFunction F Phi) : IsClosed F := by
  rw [hPhi.zeroSet_eq]
  exact isClosed_singleton.preimage Phi.continuous

/-- A penalty-function certificate supplies the fact that the map vanishes on its underlying set. -/
instance instFactEqOnZero [hPhi : IsPenaltyFunction F Phi] : Fact (EqOn Phi 0 F) :=
  ⟨hPhi.eqOn_zero⟩

end IsPenaltyFunction
