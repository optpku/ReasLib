/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal

/-!
# Fitting ideal sheaves on affine schemes

This file identifies the Fitting ideal sheaf of an associated module sheaf with the
ideal-sheaf datum induced by the corresponding module Fitting ideal.
-/

@[expose] public section

open AlgebraicGeometry
open scoped FittingIdeal

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
