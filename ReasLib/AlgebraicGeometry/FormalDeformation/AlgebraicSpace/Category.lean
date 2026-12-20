/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Flat algebraic spaces over Artinian local algebras

Objects consist of an Artinian local algebra and an algebraic space flat over
its spectrum. Morphisms have covariant base arrows and contravariant space
arrows forming cartesian squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Functor

noncomputable section

universe u

namespace FlatAlgebraicSpaceCat

/-- The spectrum of the base ring. -/
abbrev specBase (Λ : Type u) [CommRing Λ] : Scheme.{u} :=
  Spec (CommRingCat.of Λ)

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The spectrum structure morphism induced by the stored algebra structure. -/
def specHom (A : ArtinianLocalAlgCat Λ k) :
    Spec (CommRingCat.of A.carrier) ⟶ specBase Λ :=
  Spec.map (CommRingCat.ofHom (@algebraMap Λ A.carrier _ _ A.algebra))

/-- The algebraic space represented by the spectrum of an Artinian local algebra. -/
def specObj (A : ArtinianLocalAlgCat Λ k) : AlgebraicSpace (specBase Λ) :=
  ofOver (Over.mk (specHom A))

end FlatAlgebraicSpaceCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

open FlatAlgebraicSpaceCat (specBase specObj )

namespace FlatAlgebraicSpaceCat

variable {Λ k}

namespace Hom

end Hom

variable (Λ k)

end FlatAlgebraicSpaceCat
