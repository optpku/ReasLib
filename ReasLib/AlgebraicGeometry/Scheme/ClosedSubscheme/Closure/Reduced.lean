/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import Mathlib.Data.List.TFAE
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Immersion.SchemeTheoreticImage

/-!
# Scheme-theoretic closure in reduced schemes

This module re-exports the scheme-theoretic closure of an open subscheme and
the criterion for scheme-theoretic density in terms of the closure ideals on
open subsets. It also re-exports Mathlib's `List.TFAE` API for expressing the
equivalence of a list of propositions.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeTheoreticClosure

variable {X : Scheme.{u}} [IsReduced X]

end AlgebraicGeometry.SchemeTheoreticClosure

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (U : X.Opens)

end AlgebraicGeometry
