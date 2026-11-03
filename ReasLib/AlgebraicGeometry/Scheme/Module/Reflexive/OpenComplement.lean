/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Pullback

/-!
# Coherent reflexive modules across an open complement

Pullback and pushforward along an open immersion induce an equivalence on coherent reflexive
module sheaves when the local rings off the open subscheme have depth at least two.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (U : X.Opens)

end AlgebraicGeometry.Scheme.Modules
