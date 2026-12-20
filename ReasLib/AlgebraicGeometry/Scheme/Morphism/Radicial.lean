/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Radicial morphisms of schemes

This module defines radicial morphisms using residue-field extensions and
relates them to universally injective morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A scheme morphism is radicial if it is injective on points and its induced residue-field
maps are purely inseparable. -/
class Radicial (f : X ⟶ S) : Prop where
  /-- The underlying map on points is injective. -/
  toInjective : Function.Injective f
  /-- Every induced map of residue fields is purely inseparable. -/
  residueField_isPurelyInseparable (x : X) :
    (f.residueFieldMap x).hom.IsPurelyInseparable

end

end AlgebraicGeometry
