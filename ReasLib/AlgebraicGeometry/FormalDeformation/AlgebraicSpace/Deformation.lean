/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.Category

/-!
# Residue objects and deformations of algebraic spaces

An algebraic space over the residue field determines an object of the residue
fiber of the category of flat algebraic spaces. Its deformation category is
the category of arrows into that object.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Functor Opposite TypeCat

noncomputable section

universe u

namespace FlatAlgebraicSpaceCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The spectrum structure morphism induced by the residue-field algebra. -/
def residueBaseMap : Spec (CommRingCat.of k) ⟶ specBase Λ :=
  Spec.map (CommRingCat.ofHom (algebraMap Λ k))

end FlatAlgebraicSpaceCat
