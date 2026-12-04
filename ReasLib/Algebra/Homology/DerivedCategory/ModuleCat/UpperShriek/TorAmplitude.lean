/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.FiberDimension
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
public import ReasLib.RingTheory.RingHom.Fiber.Basic
public import ReasLib.Topology.KrullDimension.Local

/-!
# Upper shriek, Tor amplitude, and fiber dimension

This module gathers the upper shriek imports for fiber dimension and the
theory of relative Tor amplitude, measured after restriction of scalars.
It also re-exports the uniform Krull dimension bound for residue-field
fibers of a ring map and the local Krull dimension of a topological space
at a point.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
