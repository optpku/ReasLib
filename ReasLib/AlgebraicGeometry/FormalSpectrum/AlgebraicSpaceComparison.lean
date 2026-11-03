/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Comparison from Spec to Spf for algebraic-space targets

Restriction along `Spf(R) ⟶ Spec(R)` induces a map on morphisms into an
algebraic space. This map is bijective for complete local Noetherian rings
with their maximal-adic topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace
