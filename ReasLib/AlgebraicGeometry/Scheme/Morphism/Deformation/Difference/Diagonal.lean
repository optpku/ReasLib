/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Difference
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Diagonal

/-!
# Diagonal construction of difference conormal maps

Two morphisms over a scheme determine an ordered map to the relative self-product. When they
agree along an immersion, this map compares the relative diagonal conormal sheaf with the
conormal sheaf of the immersion and identifies the resulting map with their difference
derivation.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Deformation
