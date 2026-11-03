/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective.Deformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms

/-!
# Tangent space of a finite-projective deformation category

The dual-number fibre of the finite-projective deformation category has a canonical
trivial object, and every object in that fibre is isomorphic to it.
-/

@[expose] public section

open CategoryTheory
open Functor.Fiber
open scoped DualNumber

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat.FiniteProjective

/-- The residue object of `C_Λ` has the same field structure as `k`. -/
instance instField_residueCarrier : Field (ArtinianLocalAlgCat.residue Λ k).carrier :=
  inferInstanceAs (Field k)

/-- A `k`-module is a module over the residue carrier. -/
instance instModule_residueCarrier (V : Type u) [AddCommGroup V] [Module k V] :
    Module (ArtinianLocalAlgCat.residue Λ k).carrier V :=
  inferInstanceAs (Module k V)

/-- Finite-dimensionality of `V` is preserved under the residue carrier identification. -/
instance instFiniteDimensional_residueCarrier (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    FiniteDimensional (ArtinianLocalAlgCat.residue Λ k).carrier V :=
  inferInstanceAs (FiniteDimensional k V)

end ArtinianLocalAlgCat.FiniteProjective
