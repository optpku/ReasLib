/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Completion
public import ReasLib.RingTheory.RegularLocalRing.Flat
public import ReasLib.RingTheory.RegularLocalRing.Completion

/-!
# Regular schemes and local completion

This module gathers the imports for regular schemes, proper morphisms, and base change
along a local ring's completion. The commutative algebra imports cover descent of
regularity along flat local homomorphisms and invariance of regularity under completion
at the maximal ideal of a Noetherian local ring.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
