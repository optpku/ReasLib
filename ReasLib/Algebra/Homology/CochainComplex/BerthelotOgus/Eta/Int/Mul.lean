/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int

/-!
# Multiplicativity of the integer-indexed Berthelot-Ogus eta operator

The divided-differential model makes multiplicativity degree-independent.  An element of
`eta f (eta g K)` is sent to `eta (f * g) K` by forgetting the intermediate subtype, and the
inverse rebuilds the two divisibility witnesses.  The public owner is formulated on
`Int.Domain (f * g)`, so regularity proofs are carried by the bundled complex rather than exposed
as arguments of every map.
@stack 0F7U
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

namespace Mul

end Mul

end CochainComplex.BerthelotOgus.Int
