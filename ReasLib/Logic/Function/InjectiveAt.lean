/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Insert
public import Mathlib.Basic.ExistsUnique

/-!
# Injectivity at a point

A function is injective at a point when that point is the only preimage of its image.
The module characterizes this condition by a singleton fiber, an existence and uniqueness
statement, and the inequality of images for all other points. A globally injective function
is injective at every point.
-/

@[expose] public section

universe u v

namespace Function

variable {Q : Type u} {Y : Type v}

/-- A function `F` is injective at `qTrue` if every `q` with `F q = F qTrue` equals
`qTrue`. In other words, the datum `F qTrue` has no second preimage. -/
def InjectiveAt (F : Q → Y) (qTrue : Q) : Prop :=
  ∀ ⦃q : Q⦄, F q = F qTrue → q = qTrue

namespace InjectiveAt

/-- Recover the distinguished point from equality of images under `F`. -/
theorem eq_of_apply_eq {F : Q → Y} {qTrue q : Q} (h : InjectiveAt F qTrue)
    (hq : F q = F qTrue) : q = qTrue :=
  h hq

/-- A point distinct from `qTrue` cannot map to `F qTrue` under an identifiable datum. -/
theorem ne_apply_of_ne {F : Q → Y} {qTrue q : Q} (h : InjectiveAt F qTrue)
    (hq : q ≠ qTrue) : F q ≠ F qTrue :=
  fun hF ↦ hq (h hF)

/-- Under identifiability at `qTrue`, the fiber over `F qTrue` is exactly `{qTrue}`. -/
theorem preimage_eq_singleton {F : Q → Y} {qTrue : Q} (h : InjectiveAt F qTrue) :
    F ⁻¹' {F qTrue} = ({qTrue} : Set Q) := by
  ext q
  constructor
  · intro hq
    rw [Set.mem_singleton_iff]
    exact h (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hq))
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (congrArg F hq))

end InjectiveAt

/-- Injectivity at `qTrue` is equivalent to every point distinct from `qTrue` having an image
distinct from `F qTrue`. -/
theorem injectiveAt_iff_ne_apply_ne {F : Q → Y} {qTrue : Q} :
    InjectiveAt F qTrue ↔ ∀ ⦃q : Q⦄, q ≠ qTrue → F q ≠ F qTrue := by
  constructor
  · intro h q hq
    exact h.ne_apply_of_ne hq
  · intro h q hF
    exact Classical.byContradiction fun hq ↦ h hq hF

/-- `InjectiveAt F qTrue` is equivalent to the fiber over `F qTrue` being `{qTrue}`. -/
theorem injectiveAt_iff_preimage_eq_singleton {F : Q → Y} {qTrue : Q} :
    InjectiveAt F qTrue ↔ F ⁻¹' {F qTrue} = ({qTrue} : Set Q) := by
  constructor
  · exact InjectiveAt.preimage_eq_singleton
  · intro h q hq
    have hq_mem : q ∈ F ⁻¹' {F qTrue} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hq)
    rw [h] at hq_mem
    exact Set.mem_singleton_iff.mp hq_mem

/-- `InjectiveAt F qTrue` is equivalent to `qTrue` being the unique preimage of
`F qTrue`. -/
theorem injectiveAt_iff_existsUnique {F : Q → Y} {qTrue : Q} :
    InjectiveAt F qTrue ↔ ∃! q : Q, F q = F qTrue := by
  constructor
  · intro h
    exact ⟨qTrue, rfl, fun q hq ↦ h hq⟩
  · intro h q hq
    exact h.unique hq rfl

namespace Injective

/-- Global injectivity of `F` implies identifiability at every distinguished point. -/
theorem injectiveAt {F : Q → Y} (hF : Function.Injective F) (qTrue : Q) :
    InjectiveAt F qTrue :=
  fun {_} hq ↦ hF hq

end Injective

end Function

end
