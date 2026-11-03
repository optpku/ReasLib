/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.ClosedFiber

/-!
# Dimensions of closed fibres under field extension

This file records dimension formulas for the closed fibre at a point of a
scheme after extending the base field.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Stalk.ClosedFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]

end AlgebraicGeometry.FieldExtension.Stalk.ClosedFiber
