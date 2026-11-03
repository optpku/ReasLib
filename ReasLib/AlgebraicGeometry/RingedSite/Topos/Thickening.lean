/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Defs
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module

/-!
# Thickenings of ringed topoi

A morphism of ringed topoi is a thickening when its direct image is an equivalence of
underlying topoi, the structure-sheaf map is locally surjective, and its kernel is locally nilpotent.
A first-order thickening is a thickening whose kernel is square zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.ChangeOfRings

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

end RingedSite.ToposHom
