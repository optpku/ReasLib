/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenPair.Sections

/-!
# Affine criteria for separated scheme morphisms

The primary algebraic comparison is relative: it is the map from the pushout
of section rings over a common affine target.  The absolute tensor map over
`ℤ` is retained as an equivalent convenience interface.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/- The iff forms expose both directions of the source-facing characterization while retaining the
fine-grained implication below for callers that already have the neighborhood data. -/

end AlgebraicGeometry
