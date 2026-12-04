/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Depth
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Serre's conditions and the étale topology

This module re-exports the scheme-level depth and Serre condition APIs together
with the étale topology and the framework for local properties of objects on a
site. The condition `(S_k)` bounds the depth of each local ring below by the
minimum of `k` and its Krull dimension. The condition `(R_k)` requires regularity
at points whose local rings have Krull dimension at most `k`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.satisfiesSerreConditionS

end AlgebraicGeometry.Scheme.satisfiesSerreConditionS

namespace AlgebraicGeometry.Scheme.satisfiesSerreConditionR

end AlgebraicGeometry.Scheme.satisfiesSerreConditionR
