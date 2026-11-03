/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.GlobalSections

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 32.4.7 (Tag 01Z0): for a quasi-coherent module `ℱ₀` on a distinguished stage of a
directed inverse system of quasi-compact, quasi-separated schemes with affine transition maps,
the canonical additive-group colimit comparison for global sections of its pullbacks is an
isomorphism. -/

