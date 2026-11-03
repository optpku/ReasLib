/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical

/-!
# Naive Cotangent Complexes of Isomorphic Presentations

@stack 08Q1

This leaf records the presentation-level collapse of the naive cotangent
complex when the presentation ring already maps isomorphically to the target,
and its canonical polynomial-algebra specialization.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Algebra.Extension.NaiveCotangent.Bijective

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Extension.NaiveCotangent.Bijective

namespace Algebra.NaiveCotangent.Polynomial

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.NaiveCotangent.Polynomial
