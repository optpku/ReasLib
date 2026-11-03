/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation

/-!
# Category of flat algebras over `ArtinianLocalAlgCat`

The canonical category, base-change maps, projection, and residue slice.
-/

@[expose] public section

open CategoryTheory Functor

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

#check (FlatAlgebraCat Λ k : Type (u + 1))
#check (FlatAlgebraCat.of :
  ∀ (A : ArtinianLocalAlgCat Λ k) (P : Type u) [CommRing P] [Algebra A.carrier P]
    [Module.Flat A.carrier P], FlatAlgebraCat Λ k)
#check (FlatAlgebraCat.spec :
  ∀ (X : FlatAlgebraCat Λ k), Module.Flat X.base.carrier X.algebra)

#check (FlatAlgebraCat.ofResidue Λ k :
  ∀ (P : Type u) [CommRing P] [Algebra k P], FlatAlgebraCat Λ k)

