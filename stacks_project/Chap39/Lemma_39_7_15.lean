/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.CountableAffineOpen
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme
open CategoryTheory.MonoidalCategory CategoryTheory.MonObj

universe u

/- Lemma 39.7.15: Every group scheme over a field contains the identity point in a clopen
open subscheme that is a countable union of affine opens. -/

