/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified

/-!
# Unramified morphisms and étale-smooth locality

This module re-exports the framework for studying morphism properties of
algebraic spaces using étale maps on the source and smooth maps on the target.
It also re-exports the definition of an unramified morphism of algebraic spaces,
which requires the induced morphism of schemes in every commutative square with
étale vertical maps from schemes to be unramified.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
