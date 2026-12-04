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

/-!
# Point blowups and regular loci for arcs

This module re-exports the point blowup sequence and the regular and singular
loci of a scheme, together with the ring theory of complete local rings,
discrete valuation rings, and localization at prime ideals. These are the
ingredients for studying lifts of arcs and the regular loci of the successive
blowups.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open Hom

-- Local instance justification (search instability): `Localization.AtPrime (RingHom.ker f)` needs the canonical primality theorem, which mathlib does not register globally.
attribute [local instance] RingHom.ker_isPrime

end AlgebraicGeometry.Scheme
