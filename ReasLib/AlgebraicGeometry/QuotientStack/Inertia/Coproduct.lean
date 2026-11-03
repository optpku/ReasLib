/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sigma.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.QuotientStack.AbstractGroup
public import ReasLib.AlgebraicGeometry.Scheme.GroupAction.FixedLocus
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Coproduct of fixed-locus quotient categories

The sigma-category of the quotient categories of residual actions carries its canonical
projection to schemes over the base.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.QuotientStack.AbstractGroup
open AlgebraicGeometry.Scheme.GroupAction.FixedLocus

noncomputable section

universe u

namespace AlgebraicGeometry.QuotientStack.InertiaCoprod

variable {S : Scheme.{u}} {G : Type u} [CommGroup G] {X : Over S}

end AlgebraicGeometry.QuotientStack.InertiaCoprod
