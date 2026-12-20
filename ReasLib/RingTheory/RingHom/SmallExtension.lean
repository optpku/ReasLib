/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Small Extensions of Local Artinian Rings

This leaf owns the deformation-theoretic notion of a small extension as a
property of a commutative ring homomorphism.  The source local-Artinian data,
surjectivity, and length-one kernel are primitive; locality, Artinianness, and
square-zero consequences are exposed separately for downstream lifting
arguments.

@stack 02HS
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring map `φ : B' →+* B` is a small extension when `B'` is a local
Artinian ring, `B` is nontrivial, `φ` is surjective, and `RingHom.ker φ` has length `1` as a
`B'`-module. -/
@[stacks 02HS]
class IsSmallExtension {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    (φ : B' →+* B) : Prop where
  /-- The source of a small extension is local. -/
  [instIsLocalRingSource : IsLocalRing B']
  /-- The source of a small extension is Artinian. -/
  [instIsArtinianRingSource : IsArtinianRing B']
  /-- The target of a small extension is nontrivial. -/
  [instNontrivialTarget : Nontrivial B]
  /-- A small extension is surjective. -/
  surjective : Function.Surjective φ
  /-- The kernel of a small extension has module length one over its source. -/
  ker_length : Module.length B' (RingHom.ker φ) = 1

attribute [instance] IsSmallExtension.instIsLocalRingSource
attribute [instance] IsSmallExtension.instIsArtinianRingSource
attribute [instance] IsSmallExtension.instNontrivialTarget

namespace IsSmallExtension

end IsSmallExtension

end RingHom
