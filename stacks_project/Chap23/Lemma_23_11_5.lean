/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.TorAmplitude

@[expose] public section

open CategoryTheory.DerivedCategory.DerivedTensor

/- Lemma 23.11.5 (0FJV): for a flat finitely presented ring map, Tor amplitude `[-1, 0]` of the
naive cotangent object is equivalent to perfectness with that amplitude, syntomicity, and the
local-complete-intersection property. -/
universe u v

section

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B]
variable {f : A →+* B}
variable (hflat : f.Flat) (hfp : f.FinitePresentation)

end

