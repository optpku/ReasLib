/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.AdicCompletion.RigSmooth
public import ReasLib.RingTheory.AdicCompletion.RigFlat
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.RestrictedPowerSeries.NaiveCotangent
public import ReasLib.RingTheory.Topology.Adic.Prime

/-!
# Rig-flatness and regular-sequence kernels of rig-smooth homomorphisms
-/

@[expose] public section

universe u

open Algebra.NaiveCotangent.Restricted
open RingHom

namespace RingHom.RigSmooth

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [TopologicalRing.IsAdicRing A] [IsNoetherianRing A]
variable [CommRing B] [TopologicalSpace B] [TopologicalRing.IsAdicRing B] [IsNoetherianRing B]

end RingHom.RigSmooth
