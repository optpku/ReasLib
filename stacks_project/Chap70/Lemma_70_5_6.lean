/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Limit.GlobalSections

@[expose] public section

open AlgebraicGeometry AlgebraicSpace
open CategoryTheory Limits
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 70.5.6 (Tag 07SI): for a quasi-coherent module `ℱ₀` on a distinguished stage of a
directed inverse system of quasi-compact, quasi-separated algebraic spaces with affine
transition morphisms, the canonical additive-group colimit comparison for global sections of
its pullbacks is an isomorphism. -/

