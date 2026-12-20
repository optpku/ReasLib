/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.Basic
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

/-!
# Closed fibres at field-extension base-change points

This leaf builds the closed-fibre quotient of a base-change stalk and records
its compatible algebra structures.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Pullback
open scoped TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Stalk.ClosedFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- The extension of the source maximal ideal to a field-extension base-change stalk. -/
abbrev ideal
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (y : FieldExtension.baseChange k K f) :
    Ideal ((FieldExtension.baseChange k K f).presheaf.stalk y) :=
  Ideal.map (FieldExtension.Stalk.toSourceMap k K f y).hom
    (IsLocalRing.maximalIdeal
      (X.presheaf.stalk (FieldExtension.toSource k K f y)))

/-- The quotient presentation of the closed fibre at a field-extension base-change point. -/
abbrev quotient
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (y : FieldExtension.baseChange k K f) : Type u :=
  ((FieldExtension.baseChange k K f).presheaf.stalk y) ⧸
    ideal k K f y

namespace Source

end Source

namespace Quotient

end Quotient

namespace Tensor

end Tensor

end FieldExtension.Stalk.ClosedFiber

end AlgebraicGeometry
