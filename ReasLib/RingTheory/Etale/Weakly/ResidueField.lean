/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Weakly
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Residue fields of weakly etale maps

A weakly etale map induces algebraic and separable extensions between the
residue fields of lying-over prime ideals.  The residue-field algebra is kept
scoped to the selected pair of primes, since different pairs can produce
competing algebra structures on the same carriers.

@stack 092R
-/

universe u v

namespace Algebra.WeaklyEtale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.WeaklyEtale
