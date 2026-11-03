/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y Y' : Scheme.{u}}

/-- Restrict a candidate local deformation along an inclusion of opens. -/
def restrictHom {U' V' : X'.Opens} (h : V' ≤ U') (a' : U'.toScheme ⟶ Y') :
    V'.toScheme ⟶ Y' :=
  X'.homOfLE h ≫ a'

end AlgebraicGeometry.Scheme.Hom.Deformation
