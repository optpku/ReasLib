/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.AffineRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Sections.AffineBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Basis.SectionFamilies

/-!
# Affine basis opens for determinant pullback

`ActualDeterminantPullback.affineOfBasis` turns an object of the affine
open basis of a scheme into an affine open of that scheme. The conversion
uses the same underlying open and its proof of affineness. The surrounding
imports provide determinant pullback, affine base change for sections, and
section families on a basis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualDeterminantPullback

open ActualAffineRestriction

variable {X Y : Scheme.{u}}

variable (b : Y ⟶ X) 

def affineOfBasis (Z : Scheme.{u}) (U : BasisOpen Z.affineOpens) : Z.affineOpens :=
  ⟨U.obj, U.property⟩

end ActualDeterminantPullback
