/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.KoszulRegular.FaithfullyFlat

@[expose] public section

/-!
# Ring Equivalences and Koszul-Regular Ideals

This leaf owns transport of the Zariski-local Koszul-regular ideal condition
along ring equivalences.
-/

universe u v

namespace Ideal.IsKoszulRegularIdeal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

end Ideal.IsKoszulRegularIdeal
