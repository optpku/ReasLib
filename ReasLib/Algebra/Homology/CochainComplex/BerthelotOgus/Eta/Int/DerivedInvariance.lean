/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.AlternatingRank
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.RingTheory.Ideal.Principal

/-!
# Derived invariance of integer eta determinantal ideals

The eta determinantal ideal of a bounded-above finite-free representative is invariant under
derived isomorphism after the canonical power correction determined by its alternating rank.
@stack 0GSS
-/

@[expose] public section

open CategoryTheory
open scoped BerthelotOgus nonZeroDivisors

noncomputable section

universe u

namespace CochainComplex.BerthelotOgus.Int.DeterminantalIdeal

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.DeterminantalIdeal
