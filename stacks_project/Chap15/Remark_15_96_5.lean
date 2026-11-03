/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Reduction

@[expose] public section

/-!
# Remark 15.96.5: reduction of the Berthelot-Ogus eta complex

@stack 0F7S
-/

open scoped nonZeroDivisors
open CochainComplex.BerthelotOgus.Int.Reduction

noncomputable section

universe u v

section

variable {A : Type u} [CommRing A]
variable (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
variable (hf : f ∈ nonZeroDivisors A)
variable (hK : CochainComplex.BerthelotOgus.Int.IsTermwiseTorsionFree f K)

/- The reduced integer-indexed eta complex used in Remark 15.96.5. -/

/- Remark 15.96.5, tag `0F7S` (1): the divided map `t` to cycles modulo `f`. -/

/- Remark 15.96.5, tag `0F7S` (2): the explicit map `s` from outgoing boundaries. -/

/- Remark 15.96.5, tag `0F7S` (3): the explicit map `s'` from incoming boundaries. -/

/- The middle vertical map `(s, s')` in the diagram of Remark 15.96.5. -/

/- Remark 15.96.5, tag `0F7S`: the commutative diagram has exact rows. -/

/- The quotient map in the lower row lands canonically in ambient homology. -/

end
