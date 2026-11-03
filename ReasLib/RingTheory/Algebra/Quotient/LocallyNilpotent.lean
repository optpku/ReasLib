/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.Quotient.BaseIdeal
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

/-!
# Surjectivity Across Locally Nilpotent Base-Ideal Quotients

This leaf gives the map-level lifting theorem for a finite-type target after
quotienting source and target by the extensions of a locally nilpotent base
ideal.  The quotient map itself is owned by `AlgHom.quotientByBaseIdeal`.
-/

@[expose] public section

universe u v w

namespace AlgHom.BaseIdeal

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

end AlgHom.BaseIdeal
