/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Flat.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Glueing relatively flat quasi-coherent modules along a pushout

A thickening `i : X ⟶ X'` and an affine morphism `f : X ⟶ Y` of algebraic
spaces determine a pushout `Y ⨿_X X'`. Relatively flat quasi-coherent modules
on a test space over the pushout are equivalent to compatible pairs of
relatively flat quasi-coherent modules on the two base changes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FlatQCoh.Pushout

variable {S : Scheme.{u}} {X X' Y V' : AlgebraicSpace S} (i : X ⟶ X') (f : X ⟶ Y)
   [Affine f] 

end AlgebraicGeometry.AlgebraicSpace.FlatQCoh.Pushout
