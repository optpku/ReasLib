/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Affine

/-!
# Scheme limit setup for closed immersions

This module re-exports the affine-transition limit setup for morphisms between
quasi-compact, quasi-separated schemes over a fixed stage. The setup describes
base change to later stages and to the inverse limit.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

namespace QcqsMorphismBaseChange

end QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit
