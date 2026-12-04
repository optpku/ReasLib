/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Depth
public import ReasLib.AlgebraicGeometry.Scheme.ObjectProperty.AffineDescent

/-!
# Serre's depth condition and affine descent

This module re-exports depth and Serre's condition `(S_k)` for locally
Noetherian schemes. The condition bounds the depth of each local ring below by
the minimum of `k` and its dimension. The module also re-exports site-local
object properties and affine cover refinements for descent, including standard
refinements of syntomic covers.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.satisfiesSerreConditionS

end AlgebraicGeometry.Scheme.satisfiesSerreConditionS
