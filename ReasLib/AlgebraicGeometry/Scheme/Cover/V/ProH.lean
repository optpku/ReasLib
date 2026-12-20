/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.H
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Basic

/-!
# Standard V coverings as directed affine ph/h limits

Singleton standard `V` coverings of affine schemes are compared with directed
inverse-limit presentations by affine singleton `ph` and `h` coverings.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
namespace AffineFamilyOver

/-- A morphism between affine schemes admits a directed inverse-limit
presentation over its target by affine schemes whose stage morphisms are
singleton `ph` coverings. -/
def IsDirectedPhCover {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
    (D : OrderDual I ⥤ Scheme.{u}) (_ : ∀ i, IsAffine (D.obj i))
    (t : D ⟶ (Functor.const (OrderDual I)).obj Y)
    (π : (Functor.const (OrderDual I)).obj X ⟶ D),
      Nonempty (IsLimit (⟨X, π⟩ : Cone D)) ∧
        π ≫ t = (Functor.const _).map f ∧
          ∀ i, PhCovering (fun _ : Unit ↦ D.obj i) (fun _ : Unit ↦ t.app i)

/-- A morphism between affine schemes admits a directed inverse-limit
presentation over its target by affine schemes whose stage morphisms are
singleton `h` coverings. -/
def IsDirectedHCover {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
    (D : OrderDual I ⥤ Scheme.{u}) (_ : ∀ i, IsAffine (D.obj i))
    (t : D ⟶ (Functor.const (OrderDual I)).obj Y)
    (π : (Functor.const (OrderDual I)).obj X ⟶ D),
      Nonempty (IsLimit (⟨X, π⟩ : Cone D)) ∧
        π ≫ t = (Functor.const _).map f ∧
          ∀ i, Scheme.HCovering (fun _ : Unit ↦ Over.mk (t.app i))

end AffineFamilyOver
end AlgebraicGeometry
