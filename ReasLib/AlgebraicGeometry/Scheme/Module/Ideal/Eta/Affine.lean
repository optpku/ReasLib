/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta

/-!
# Affine comparison for eta complexes of ideal sheaves

This file constructs the comparison between the eta complex of affine sections
and the affine sections of the ideal-sheaf eta complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.Eta

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData.Eta
