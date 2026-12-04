/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeRestriction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Properties of module sheaves on algebraic spaces

This module collects sheafification and restriction to schemes for modules on
the small étale site of an algebraic space. It also re-exports the theory of
module sheaves on schemes and the general theory of generators and
quasi-coherence for sheaves of modules.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
