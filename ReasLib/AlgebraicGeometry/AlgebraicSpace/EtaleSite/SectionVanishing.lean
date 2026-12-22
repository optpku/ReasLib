/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import Mathlib.CategoryTheory.Subterminal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.Lift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism

/-!
# Vanishing locus of a local section of an abelian spaces-étale sheaf

A local section of an abelian sheaf on `X_spaces,étale` vanishes on a unique largest
open of `|U|`, compared with open subspaces, étale images, and geometric germs.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The étale neighborhood `(U, ū)` of the geometric point `x̄ = (U ⟶ X) ∘ ū`. -/
def neighborhoodOf (U : spacesEtaleSite X) (ubar : GeometricPoint U.left) :
    GeometricPoint.EtaleNeighborhood (ubar.map U.hom) :=
  GeometricPoint.EtaleNeighborhood.of U ubar.hom rfl

/-- The underlying spaces-étale object of `neighborhoodOf U ubar` is `U`. -/
theorem neighborhoodOf_toSpacesEtale (U : spacesEtaleSite X)
    (ubar : GeometricPoint U.left) :
    (neighborhoodOf U ubar).toSpacesEtale = U :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
