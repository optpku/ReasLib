/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Point map of a family of schemes over a common target -/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- The point map of an indexed family over `T`, independent of any covering property. -/
abbrev coveringPointMap (family : ι → Over T) : (Σ i, (family i).left) → T :=
  fun p ↦ (family p.1).hom.base p.2

/-- On each summand, the point map is the given structure morphism. -/
@[simp] theorem coveringPointMap_apply
    (family : ι → Over T) (p : Σ i, (family i).left) :
    coveringPointMap family p = (family p.1).hom.base p.2 := rfl

/-- Surjectivity of the map on the disjoint union expresses joint surjectivity. -/
theorem surjective_coveringPointMap_iff (family : ι → Over T) :
    Function.Surjective (coveringPointMap family) ↔
      ∀ x : T, ∃ i, ∃ y : (family i).left, (family i).hom.base y = x := by
  constructor
  · intro h x
    obtain ⟨⟨i, y⟩, hy⟩ := h x
    exact ⟨i, y, hy⟩
  · intro h x
    obtain ⟨i, y, hy⟩ := h x
    exact ⟨⟨i, y⟩, hy⟩

end AlgebraicGeometry.Scheme
