/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Algebra.TensorProduct.EqLocus

/-!
# Equalizer rings after coefficient base change

This module constructs the induced endpoint maps, their equalizer ring, and the canonical map
from the new coefficient ring.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

universe u

namespace RingHom.EqLocusBaseChange

variable {A B C' : Type u} [CommRing A] [CommRing B] [CommRing C']

end RingHom.EqLocusBaseChange
