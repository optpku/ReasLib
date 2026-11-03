/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.RelativeForms
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom.DerivedAdjunction
open scoped AlgebraicGeometry

universe u

/- Lemma 50.17.1: with notation as in More on Morphisms, Lemma 37.17.3, for a ≥ 0 the map
Ω^a_{X/S} → b_* Ω^a_{X'/S} is an isomorphism, the map Ω^a_{Z/S} → p_* Ω^a_{E/S} is an
isomorphism, and Rb_* Ω^a_{X'/S} → i_* Rp_* Ω^a_{E/S} is an isomorphism on cohomology sheaves
in degree ≥ 1. -/

