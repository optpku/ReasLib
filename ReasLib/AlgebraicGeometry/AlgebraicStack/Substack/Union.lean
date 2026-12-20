/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack

/-!
# Unions of open substacks
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.AlgebraicStack.Substack

/-- An object belongs to the union of a family of substacks when arrows from
objects in the family jointly cover every point of its base scheme. -/
def iUnion {S : Scheme.{u}} {X : GroupoidsOver S} {I : Type v}
    (P : I → ObjectProperty X.total) : ObjectProperty X.total :=
  fun x ↦ ∀ t : (X.p.obj x).left,
    ∃ (i : I) (y : X.total) (f : y ⟶ x) (s : (X.p.obj y).left),
      P i y ∧ (X.p.map f).left.base s = t

/-- Membership in the union means that each point of the base scheme is in
the image of an arrow from an object in one of the family members. -/
theorem iUnion_iff {S : Scheme.{u}} {X : GroupoidsOver S} {I : Type v}
    (P : I → ObjectProperty X.total) (x : X.total) :
    iUnion P x ↔ ∀ t : (X.p.obj x).left,
      ∃ (i : I) (y : X.total) (f : y ⟶ x) (s : (X.p.obj y).left),
        P i y ∧ (X.p.map f).left.base s = t := Iff.rfl

end AlgebraicGeometry.AlgebraicStack.Substack
