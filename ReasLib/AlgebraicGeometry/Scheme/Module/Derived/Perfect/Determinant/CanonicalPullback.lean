/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Sections.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Basis.SectionFamilies

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualDeterminantPullback

open ActualAffineRestriction ActualGlobalDeterminant

variable {X Y : Scheme.{u}}

variable (b : Y ⟶ X) 

def affineOfBasis (Z : Scheme.{u}) (U : BasisOpen Z.affineOpens) : Z.affineOpens :=
  ⟨U.obj, U.property⟩

end ActualDeterminantPullback
