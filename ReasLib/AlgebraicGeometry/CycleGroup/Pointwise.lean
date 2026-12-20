/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.Algebra.KTheory.Milnor.DegreeZero

/-!
# Pointwise coefficients for cycle groups

For a weight function on a scheme and a fixed weight, `Coefficients` is the
product of the degree-zero Milnor K-groups of the residue fields at points of
that weight. The families with only finitely many nonzero coefficients on
each quasicompact open form the additive subgroup `locallyFinite`.
-/

@[expose] public section

open AlgebraicGeometry Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup.Pointwise

variable {X : Scheme.{u}}

/-- The unrestricted product of degree-zero Milnor K-groups of residue fields of
points of weight `k`. -/
abbrev Coefficients (d : X → ℤ) (k : ℤ) : Type u :=
  (x : {x : X // d x = k}) → MilnorK.Group 0 (X.residueField x.1)

/-- A coefficient family is locally finite when every quasi-compact open meets only
finitely many nonzero terms. -/
def IsLocallyFinite {d : X → ℤ} {k : ℤ} (n : Coefficients d k) : Prop :=
  ∀ U : X.Opens, IsCompact (U : Set X) → {x | x.1 ∈ U ∧ n x ≠ 0}.Finite

/-- The zero coefficient family is locally finite. -/
private theorem zero_isLocallyFinite (d : X → ℤ) (k : ℤ) :
    IsLocallyFinite (0 : Coefficients d k) := by
  intro U _
  simp

/-- Addition preserves local finiteness of coefficient families. -/
private theorem add_isLocallyFinite {d : X → ℤ} {k : ℤ} {a b : Coefficients d k}
    (ha : IsLocallyFinite a) (hb : IsLocallyFinite b) :
    IsLocallyFinite (a + b) := by
  intro U hU
  refine ((ha U hU).union (hb U hU)).subset ?_
  intro x hx
  by_cases hax : a x = 0
  · show x ∈ {x | x.1 ∈ U ∧ a x ≠ 0} ∪ {x | x.1 ∈ U ∧ b x ≠ 0}
    exact Or.inr ⟨hx.1, by simpa [Pi.add_apply, hax] using hx.2⟩
  · show x ∈ {x | x.1 ∈ U ∧ a x ≠ 0} ∪ {x | x.1 ∈ U ∧ b x ≠ 0}
    exact Or.inl ⟨hx.1, hax⟩

/-- Negation preserves local finiteness of coefficient families. -/
private theorem neg_isLocallyFinite {d : X → ℤ} {k : ℤ} {a : Coefficients d k}
    (ha : IsLocallyFinite a) : IsLocallyFinite (-a) := by
  intro U hU
  simpa only [Pi.neg_apply, neg_ne_zero] using ha U hU

/-- The subgroup of locally finite families in the unrestricted product of degree-zero
Milnor K-groups of residue fields. -/
@[no_expose] def locallyFinite (d : X → ℤ) (k : ℤ) : AddSubgroup (Coefficients d k) where
  carrier := {n | IsLocallyFinite n}
  zero_mem' := zero_isLocallyFinite d k
  add_mem' := add_isLocallyFinite
  neg_mem' := neg_isLocallyFinite

/-- Membership in the locally finite subgroup is local finiteness of the coefficient family. -/
theorem mem_locallyFinite_iff {d : X → ℤ} {k : ℤ} (n : Coefficients d k) :
    n ∈ locallyFinite d k ↔ IsLocallyFinite n := Iff.rfl

end AlgebraicGeometry.CycleGroup.Pointwise
