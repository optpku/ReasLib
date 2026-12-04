/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.LocallyConstant
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Stalks and locally constant étale module sheaves

This module brings together geometric stalks of étale sheaves of modules
and the definition of locally constant sheaves with finite-type module
models. It also reexports the pointed neighborhood and stalk imports
for specialization, along with the definition of a Noetherian ring.
-/

open CategoryTheory AlgebraicGeometry

universe u

@[expose] public section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]

end AlgebraicGeometry.Scheme
