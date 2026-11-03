/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Higher Direct Images of Module Sheaves

This leaf owns the classical higher direct images of module sheaves along a
morphism of ringed sites.  It is the module-valued specialization of a right
derived direct-image functor.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

namespace HigherDirectImage

end HigherDirectImage

section TypedCheck

variable  [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

variable  (i : ℕ)

end TypedCheck

end RingedSite.Hom
