/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.Algebra.Polynomial.ArtinSchreier
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.ZMod

/-!
# The affine line and change of base field

`AlgebraicGeometry.Etale.AffineLine.scheme` is the one-dimensional affine
space over the spectrum of a commutative ring. A field extension
`k ⟶ k'` induces a map from the affine line over `k'` to the affine line
over `k` via the corresponding map of spectra.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Etale.AffineLine

/-- The affine line over the spectrum of a commutative ring. -/
abbrev scheme (R : Type u) [CommRing R] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); Spec (CommRingCat.of R))

/-- The morphism of affine lines induced by an extension of fields. -/
def mapOfAlgebra (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    scheme k' ⟶ scheme k :=
  AffineSpace.map (ULift.{u} (Fin 1)) (Spec.map (CommRingCat.ofHom (algebraMap k k')))

end AlgebraicGeometry.Etale.AffineLine
