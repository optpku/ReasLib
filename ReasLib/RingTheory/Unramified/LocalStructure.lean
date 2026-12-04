/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType

/-!
# Local structure of unramified algebras

This module re-exports the local structure theorem for finite type algebras unramified at a
prime. After inverting an element outside that prime, the algebra is a quotient of a standard
étale algebra. It also re-exports the corresponding local descriptions of étale and smooth
algebras, basic properties of local ring homomorphisms, and stability of essentially finite
type ring homomorphisms under composition and base change.
-/

@[expose] public section

universe u v

namespace RingHom.FormallyUnramified

end RingHom.FormallyUnramified
