/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Scalar extension along an isomorphism of ring sheaves

Reverse restriction of scalars is a concrete left adjoint. Comparing it with the
chosen scalar-extension adjoint gives a reverse map for the chosen unit.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}}

variable (e : R ≅ S) [(restrictScalars.{z} e.hom).IsRightAdjoint]

end SheafOfModules.ChangeOfRings
