/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.OverRing
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.Algebra.Polynomial.ArtinSchreier
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.ZMod

/-!
# The affine line and change of base field

`Scheme.affineSpaceOfRing 1 R` is the one-dimensional affine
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

/-- The morphism of affine lines induced by an extension of fields. -/
def mapOfAlgebra (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Scheme.affineSpaceOfRing 1 k' ⟶ Scheme.affineSpaceOfRing 1 k :=
  AffineSpace.map (ULift.{u} (Fin 1)) (Spec.map (CommRingCat.ofHom (algebraMap k k')))

end AlgebraicGeometry.Etale.AffineLine
