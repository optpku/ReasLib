/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber

/-!
# The section of the dual-number projection

The constant-coefficient inclusion splits the projection from the dual numbers to the
residue-field object in the category of Artinian local algebras.
-/

@[expose] public section

open CategoryTheory TrivSqZeroExt

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The constant-coefficient inclusion into the dual numbers is a local homomorphism. -/
instance residueInclusion_isLocalHom :
    IsLocalHom ((inlAlgHom k k k).restrictScalars Λ) where
  map_nonunit scalar h_unit :=
    IsUnit.of_map ((inlAlgHom k k k).restrictScalars Λ).toRingHom scalar h_unit

end ArtinianLocalAlgCat
