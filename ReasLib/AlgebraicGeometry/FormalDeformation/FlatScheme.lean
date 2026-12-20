/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Flat schemes over Artinian local algebras
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

noncomputable section

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatSchemeCat

/-- An Artinian local algebra together with a scheme flat over its spectrum. -/
structure Object where
  /-- The Artinian local base algebra. -/
  base : ArtinianLocalAlgCat Λ k
  /-- The scheme over the base algebra. -/
  scheme : Scheme.{u}
  /-- The structure morphism to the spectrum of the base algebra. -/
  structureHom : scheme ⟶ Spec (CommRingCat.of base.carrier)
  /-- The structure morphism is flat. -/
  isFlat : AlgebraicGeometry.Flat structureHom

/-- Construct explicit flat-scheme data from a base, a scheme, and a flat structure map. -/
def Object.of (base : ArtinianLocalAlgCat Λ k) (scheme : Scheme.{u})
    (structureHom : scheme ⟶ Spec (CommRingCat.of base.carrier))
    (isFlat : AlgebraicGeometry.Flat structureHom) : Object Λ k :=
  ⟨base, scheme, structureHom, isFlat⟩

end FlatSchemeCat

/-- The categorical interface of schemes flat over Artinian local algebras. -/
def FlatSchemeCat := FlatSchemeCat.Object Λ k

namespace FlatSchemeCat

variable {Λ k}

/-- The base algebra of a flat scheme. -/
def base (P : FlatSchemeCat Λ k) : ArtinianLocalAlgCat Λ k := Object.base P

/-- The underlying scheme of a flat scheme over an Artinian local algebra. -/
def scheme (P : FlatSchemeCat Λ k) : Scheme.{u} := Object.scheme P

/-- The structure map of a flat scheme to the spectrum of its base algebra. -/
def structureHom (P : FlatSchemeCat Λ k) : P.scheme ⟶ Spec (CommRingCat.of P.base.carrier) :=
  Object.structureHom P

/-- The stored flatness proof of the structure map of a flat scheme. -/
abbrev flatness (P : FlatSchemeCat Λ k) : AlgebraicGeometry.Flat P.structureHom :=
  Object.isFlat P

/-- Pair an Artinian local algebra with a scheme flat over its spectrum. -/
def of (A : ArtinianLocalAlgCat Λ k) (X : Scheme.{u})
    (structureHom : X ⟶ Spec (CommRingCat.of A.carrier))
    (isFlat : AlgebraicGeometry.Flat structureHom) : FlatSchemeCat Λ k :=
  Object.of Λ k A X structureHom isFlat

namespace Hom

end Hom

section Forget

variable (Λ k)

end Forget

end FlatSchemeCat
