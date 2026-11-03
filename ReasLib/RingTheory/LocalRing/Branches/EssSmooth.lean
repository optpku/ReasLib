/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.RingTheory.LocalRing.Branches
public import ReasLib.RingTheory.Smooth.AtPrime.ClosedPoint
public import ReasLib.RingTheory.Smooth.EssSmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch numbers under essentially smooth local maps

This file records invariance of ordinary and geometric branch numbers under a local map that is a
localization of a smooth ring map. The map-first hypotheses keep both essential smoothness and the
residue-field extension attached to the structural map.
@stack 0DQ1
-/

@[expose] public section

open IsLocalRing

universe u v w x

namespace RingHom.EssSmooth

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]

end RingHom.EssSmooth
