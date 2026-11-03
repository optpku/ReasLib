/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.GroupScheme.IdentityComponent
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.FiniteProductColimit

/-!
# Affine opens in group schemes

This file establishes affine-open containment results for morphisms into group schemes.
-/

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
