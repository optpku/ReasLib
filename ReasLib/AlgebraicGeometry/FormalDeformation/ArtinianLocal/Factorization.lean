/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension

/-!
# Factorization into small extensions

Surjective morphisms of residue-identified Artinian local algebras factor into
finitely many small extensions.
-/

@[expose] public section

open CategoryTheory ComposableArrows

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
