/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.ExceptionalPair

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 55.9.11: two distinct intersecting exceptional components force a special fibre
with two multiplicity-one projective lines whose scheme-theoretic intersection is the
closed-point residue-field spectrum, and generic genus zero. -/

