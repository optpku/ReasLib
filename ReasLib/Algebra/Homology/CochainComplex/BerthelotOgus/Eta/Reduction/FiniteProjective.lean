/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.FiniteLocallyFree
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Pair.FiniteProjective
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite

/-!
# Finite-projective terms of the reduced eta complex

Under a principal eta determinantal ideal, the corresponding eta term is finite locally free.
Reduction modulo `(f)` therefore produces a finite projective source for the reduced visible-power
pair map, whose two target factors are finite projective as well.
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Nat.Reduction

open CochainComplex.BerthelotOgus.Nat.Pair
open CochainComplex.BerthelotOgus.Nat.Reduction.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.Reduction
