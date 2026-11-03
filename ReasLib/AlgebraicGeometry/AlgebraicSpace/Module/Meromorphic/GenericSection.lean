/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.UnitDenominators
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.ResidualConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Regular
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi

/-! # A genuine ordinary generic vector and meromorphic section

At an ordinary residue point p, the actual pulled-back module on Spec K
has a terminal chart. Its sections there form its K-fibre through the
canonical Spec–Γ ring map. Evaluate actual meromorphic pullback at that
chart, contract its unit denominators, then invert that specified generic
restriction. No geometric/separable closure or chosen section is used.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.GenericSection

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

variable (X)  [AlgebraicSpace.IsQuasiSeparated X]
    {η : Points X} 

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.GenericSection
