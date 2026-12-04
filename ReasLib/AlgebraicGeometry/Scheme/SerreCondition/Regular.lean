/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition

/-!
# Regular schemes and Serre's conditions

This module re-exports regularity of schemes, expressed through affine open
neighborhoods with regular coordinate rings, and Serre's conditions for
schemes. These include `(R_k)`, which requires regularity of the stalks of
Krull dimension at most `k`, and the depth condition `(S_k)`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
