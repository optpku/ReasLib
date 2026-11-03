/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over

/-!
# The deformation category of a finite-dimensional vector space

The residue-fibre object and its slice in the category of finite projective
modules over Artinian local algebras.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat.FiniteProjective

end ArtinianLocalAlgCat.FiniteProjective
