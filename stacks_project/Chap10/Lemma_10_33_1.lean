/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Localization.ClosedImage
import StacksCheckRecall

/-!
# Closed images on prime spectra

@stack 02JH
-/

@[expose] public section

/- Lemma 10.33.1: if the image of `Spec(S⁻¹R) → Spec(R)` is closed, then `S⁻¹R` is isomorphic to
the quotient `R / I` for some ideal `I ⊆ R`. -/

/- Closed image of `Spec(S⁻¹R) → Spec(R)` forces the localization map `R → S⁻¹R` to be
surjective. -/

