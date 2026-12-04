/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Group
public import ReasLib.CategoryTheory.RepresentablePresheaf

/-!
# Prerequisites for pullback in relative Picard theory

This module re-exports the relative Picard group infrastructure alongside the
definition of an abelian variety as a proper, geometrically integral group scheme.
It also exports maps between representing objects induced by natural
transformations of presheaves, subfunctor images, and closed-field conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] 

end AlgebraicGeometry.RelativePicard
