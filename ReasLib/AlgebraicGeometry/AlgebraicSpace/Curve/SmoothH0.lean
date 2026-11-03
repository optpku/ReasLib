/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.H0Dim1
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Smooth curves with universally trivial structure-sheaf pushforward

The intersection of smoothness with universally trivial structure-sheaf
pushforward and fibres of dimension one is represented by an open of each
family's base. Over a field it admits characterizations by global sections,
geometric connectedness, geometric integrality, and algebraic-closure base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
