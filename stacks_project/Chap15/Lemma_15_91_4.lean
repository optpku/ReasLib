/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Finite
import StacksCheckRecall

/-!
# Lemma 15.91.4

Finite generation is detected after tensoring with the product of the
compatible base-change ring and the away localization.

@stack 0BNN
-/

@[expose] public section

open scoped TensorProduct
open LocalizedModule.Away.BeauvilleLaszlo

universe u v w

namespace Lemma_15_91_4

variable {R : Type u} [CommRing R]
variable {R' : Type v} [CommRing R']
variable (φ : R →+* R') (f : R)
variable (hquot : ∀ n : ℕ+, Function.Bijective
  (principalPowerIdealImageQuotientMap φ f n))
variable {M : Type w} [AddCommGroup M] [Module R M]

/- Lemma 15.91.4 (0BNN): finite generation over `R` is equivalent to
finite generation after base change to `R' × R_f`. -/

/- In particular, finiteness after base change to the principal-adic
completion and the away localization implies finiteness over `R`. -/

end Lemma_15_91_4
