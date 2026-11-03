/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.PointSequence
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import ReasLib.RingTheory.Completion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open Hom

-- Local instance justification (search instability): `Localization.AtPrime (RingHom.ker f)` needs the canonical primality theorem, which mathlib does not register globally.
attribute [local instance] RingHom.ker_isPrime

end AlgebraicGeometry.Scheme
