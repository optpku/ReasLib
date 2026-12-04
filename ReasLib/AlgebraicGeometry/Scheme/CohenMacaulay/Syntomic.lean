/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.SerreCondition
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition.Syntomic

/-!
# Cohen-Macaulay schemes and affine descent

This module re-exports the affine-local Cohen-Macaulay property together with
stalkwise depth and Serre's conditions for locally Noetherian schemes. It also
exports affine descent infrastructure through the Serre-condition module for
syntomic morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.CohenMacaulay

end AlgebraicGeometry.Scheme.CohenMacaulay
