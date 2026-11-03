/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.RelativeForms
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 50.16.1: for a ≥ 0 the map Ω^a_{X/S} → b_* Ω^a_{L/S} is an isomorphism, the map
Ω^a_{Z/S} → p_* Ω^a_{P/S} is an isomorphism, and Rb_* Ω^a_{L/S} → i_* Rp_* Ω^a_{P/S} is an
isomorphism on cohomology sheaves in degree ≥ 1. -/

