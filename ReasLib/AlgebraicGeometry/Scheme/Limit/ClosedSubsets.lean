/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Closed subsets in inverse limits of schemes

This module re-exports Mathlib's results on cofiltered limits of schemes with
affine transition morphisms. In particular, a compatible family of nonempty
quasi-compact closed subsets contains the projections of a common point of the
limit. The same conclusion holds for families indexed by objects over a fixed
stage.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit
