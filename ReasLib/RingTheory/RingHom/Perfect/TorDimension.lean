/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.RingTheory.RingHom.TorDimension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Tor dimension for perfect ring maps

The intrinsic polynomial-presentation definition of a perfect ring map is
related here to finite Tor dimension in the canonical ModuleCat derived-tensor
model.

@stack 067H
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace RingHom

/- Proof strategy: this is the source-facing spelling of `RingHom.isPerfectRingMap_iff`; use that
canonical class characterization without unfolding the Tor-dimension model. -/

namespace IsPerfectRingMap

/- Proof strategy: project `h.finiteTorDimension`, or equivalently the second component of
`RingHom.isPerfectRingMap_iff`. -/

/- Proof strategy: apply the reverse implication of `RingHom.isPerfectRingMap_iff` to
`⟨h_pseudo, h_tor⟩`. -/

end IsPerfectRingMap

end RingHom

namespace Algebra

/- Proof strategy: specialize the intrinsic RingHom characterization to `algebraMap A B`; no
change of module or algebra structure is required in this formulation. -/

/- Proof strategy: apply `RingHom.IsPerfectRingMap.hasFiniteTorDimension` to the algebra map. -/

end Algebra
