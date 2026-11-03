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

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open Deformation IsLocalRing Matrix Matrix.GeneralLinearGroup

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
