/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Affine
import ReasLib.AlgebraicGeometry.Scheme.Limit.ClosedImmersion

/-!
# Inverse-system base change for studying separatedness

This module re-exports the base-change setup for a morphism between
quasi-compact, quasi-separated schemes over a fixed stage of a directed
inverse system with affine transition morphisms. The setup gives the
pullback of the morphism to each later stage and to the inverse limit.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

namespace QcqsMorphismBaseChange

end QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit
