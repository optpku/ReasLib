/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme.LinearSubspace
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Hyperelliptic

/-!
# Imports for secants of curves in projective space

This module re-exports the description of lines in projective three-space by
two independent linear equations, together with projective twisting sheaves and
operations on closed subschemes via ideal sheaves. It also collects line-bundle
pullback, degree, genus, and the imports for hyperelliptic curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

open ProjectiveSpace
open ProjectiveSpace.ClosedSubscheme

end AlgebraicGeometry.Curve
