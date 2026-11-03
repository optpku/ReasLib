/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.RingTheory.Completion.LocalRing

@[expose] public section

noncomputable section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsCompleteLocalRing A]

end Ideal.LocalCohomology
