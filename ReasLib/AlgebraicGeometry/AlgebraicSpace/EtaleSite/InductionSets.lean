/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood

/-!
# Collections for qcqs induction on the spaces-étale site

Collections of objects of `X_spaces,étale` support quasi-compact quasi-separated
induction when their members are quasi-compact and absolutely quasi-separated,
they are closed under quasi-compact opens, and they contain every affine object.
Examples arise from absolute separatedness, absolute affine-diagonality, and
quasi-compact opens of the base space or affine objects of the site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Quasi-compact objects of `X_spaces,étale` that are open subspaces of `X` or
open subspaces of an affine object of the site. -/
def qcqsGeneratedSpacesEtale {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Set (spacesEtaleSite X) :=
  {W | IsQuasiCompact W.left ∧
    (IsOpenImmersion W.hom ∨
      ∃ (V : spacesEtaleSite X) (j : W ⟶ V),
        IsAffine V.left ∧ IsOpenImmersion j.left)}

end AlgebraicGeometry.AlgebraicSpace
