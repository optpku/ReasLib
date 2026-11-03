/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generators in residue fields

This leaf relates a generating set of an algebra to the image of its prime quotient in the
corresponding residue field.  The statements are independent of the predicate that supplied the
generating set.
-/

@[expose] public section

universe u v

namespace Ideal.ResidueField

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Ideal.ResidueField
