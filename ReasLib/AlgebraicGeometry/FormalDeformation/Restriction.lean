/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme

/-!
# Restriction of scheme deformations to an open subscheme

A morphism `(f, g) : (B, Y) ⟶ (A, X)` of flat scheme pairs has a
corresponding open of `Y` for each open `U ⊂ X`. Restricting along that
open yields a functor `Def_X ⥤ Def_U` of deformation categories over
`ArtinianLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace FlatSchemeCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace Hom

variable {Λ k}

end Hom

end FlatSchemeCat

end
