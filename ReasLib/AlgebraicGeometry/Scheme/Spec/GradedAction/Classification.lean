/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Spec.GradedAction

/-!
# Multiplicative-group actions from graded affine rings

This module re-exports the construction of the multiplicative-group action on
the spectrum of an integer-graded commutative ring. The Laurent coaction sends
a homogeneous element of degree `n` to its tensor with the Laurent monomial
of degree `n`. The exports include the coaction identities and the induced
action on the affine spectrum.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GradedSpec

end AlgebraicGeometry.GradedSpec
