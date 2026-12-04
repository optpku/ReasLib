/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHomProperties
public import ReasLib.RingTheory.RingHom.IndZariski

/-!
# Ind-Zariski ring maps and base change

This module re-exports Mathlib's framework for properties of commutative ring
homomorphisms and the theory of ind-Zariski ring maps. An ind-Zariski ring map
is a filtered colimit of local isomorphisms.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace RingHom

namespace IndZariski

end IndZariski

namespace IndZariski.Raw

section

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

end

end IndZariski.Raw

end RingHom
