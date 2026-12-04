/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Thickening

/-!
# Flat quasi-coherent modules and pushouts along thickenings

The public imports bring together pullback and base change for flat
quasi-coherent modules, locally finitely presented scheme morphisms, and
the categorical tools for scheme pushouts along thickenings. The local
context is a span whose legs are a thickening and an affine morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open SheafOfModules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FlatQCoh.Pushout

variable {X X' Y V' : Scheme.{u}} (i : X ⟶ X') (f : X ⟶ Y)
  [IsThickening i] [IsAffineHom f] 

end AlgebraicGeometry.Scheme.FlatQCoh.Pushout
