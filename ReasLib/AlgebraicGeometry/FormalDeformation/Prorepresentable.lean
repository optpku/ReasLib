/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Inclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Functor

/-!
# Imports for prorepresentability in formal deformation theory

This module re-exports the Yoneda lemma, the category of elements, and functor
whiskering, together with deformation categories and predeformation functors.
It also re-exports the inclusion of Artinian local algebras into complete local
algebras and the residue scalar structures on complete local algebras. These
provide the setting for comparing a functor on Artinian local algebras with the
functor of local algebra maps from a complete local algebra.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat

namespace CategoryTheory.Functor

end CategoryTheory.Functor
