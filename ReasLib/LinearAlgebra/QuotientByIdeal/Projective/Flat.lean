/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Projective

/-!
# Projectivity from a flat nilpotent quotient

This leaf owns the nilpotent-thickening criterion that upgrades a flat module to a projective
module once its quotient by the nilpotent ideal is projective.
-/

@[expose] public section

universe u v

namespace Module.Projective

variable {R : Type u} [CommRing R]
variable {I : Ideal R}
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]

end Module.Projective
