/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Imports for pullback of logarithmic Chern classes

This module reexports the logarithmic-forms interface for the first de Rham
Chern class and the pullback of line bundle classes in Picard groups along
scheme morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X' S' : Scheme.{u}} {g : X' ⟶ X} {h : X ⟶ S} {h' : X' ⟶ S'}
variable {k : S' ⟶ S}

namespace ChernPullback

end ChernPullback

end AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
