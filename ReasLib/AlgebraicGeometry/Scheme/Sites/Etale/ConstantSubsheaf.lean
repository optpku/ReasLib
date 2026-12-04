/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Topology.Sober

/-!
# Constant sheaves and geometric points of the étale site

This module re-exports the constant sheaf functor and the conservative family of
points of the small étale site obtained from spectra of separably closed fields.
It also makes abelian groups, module sheaves, and sober spaces available.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
