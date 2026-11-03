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

/- Lemma 23.11.4 (0FJT): for a perfect map of Noetherian rings, Tor amplitude `[-1, 0]` of the
naive cotangent object is equivalent both to perfectness with that amplitude and to the map being
a local complete intersection. -/
universe u v

section

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable {f : A →+* B}
variable (hperfect : f.IsPerfectRingMap)

end

