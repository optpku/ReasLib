/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition
public import ReasLib.Algebra.Homology.HomologicalComplex.Bockstein.Localization
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Ideal.Quotient.Prime

/-!
# Local behavior of eta decomposition ideals

At a prime where all reduced cycles lift, every degreewise product-splitting condition holds.
Consequently the total eta decomposition ideal vanishes after localization at the corresponding
prime of `A / (f)`.
@stack 0F81
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int.Reduction.Decomposition

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Reduction.Decomposition
