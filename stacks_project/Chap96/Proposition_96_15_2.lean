/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Grothendieck
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Additive
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.GroupoidsOver

universe u

section

/- Proposition 96.15.2 (1): for an algebraic stack `𝒳` over a scheme `S`, the category of
quasi-coherent `𝒪_𝒳`-modules is Grothendieck abelian. -/

variable {S : Scheme.{u}} (X : GroupoidsOver S) 

/- Proposition 96.15.2 (2): the inclusion `QCoh.inclusion X : QCoh X ⥤
SheafOfModules.{u} (GroupoidsOver.structureSheaf X)` has a right adjoint. -/

end
