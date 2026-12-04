/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.DeJong
public import ReasLib.RepresentationTheory.Deformation.FixedDeterminant
public import ReasLib.RepresentationTheory.Matrix

/-!
# Imports for deformation of representations

This module brings together finite étale theory, fixed-determinant deformation of
representations, and matrix representations. The matrix API includes conjugacy of
general linear group valued representations and absolute irreducibility after scalar
extension to an algebraic closure. The exports also include characteristic of rings,
complex p-adic numbers, and flat modules.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open Deformation IsLocalRing Matrix Matrix.GeneralLinearGroup

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
