/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Perfect ring maps

The intrinsic definition combines pseudo-coherence with finite Tor dimension
of the target over the source.  Polynomial-presentation criteria live in the
separate `Perfect.Presentation` leaf.

@stack 067H
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace RingHom

/-- A commutative ring map is perfect when it is pseudo-coherent and its target has finite Tor
dimension over the source. -/
@[stacks 067H "Definition 15.83.1 (2), perfect ring map"]
class IsPerfectRingMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) : Prop extends
    IsPseudoCoherentRingMap f where
  /-- The target, regarded as a module over the source, has finite Tor dimension. -/
  finiteTorDimension : f.HasFiniteTorDimension

/- Proof strategy: unfold the extending class, project `toIsPseudoCoherentRingMap` and
`finiteTorDimension` in one direction, and apply `IsPerfectRingMap.mk` in the other. -/

/- Proof strategy: combine `RingHom.instIsPseudoCoherentRingMapId` with the zero Tor-dimension
bound for restriction along the identity ring homomorphism, then use `isPerfectRingMap_iff`. -/

end RingHom
