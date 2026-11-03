/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.Fpqc

/-!
# The Isom functor of quasi-coherent modules on an algebraic space

The invertible module maps form a subfunctor of the Hom presheaf on schemes
over the base algebraic space. This presheaf satisfies fpqc descent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
