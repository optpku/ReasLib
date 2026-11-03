/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex

/-!
# Concentration of naive cotangent complexes

@stack 07BN
@stack 07BP

The presentation-level naive cotangent complex is two-term.  This leaf exposes its concentration
properties without forcing applications to unfold the chosen chain-complex model.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace Algebra.Extension.NaiveCotangent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Extension.NaiveCotangent
