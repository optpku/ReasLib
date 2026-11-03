/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.IdealSystem
public import ReasLib.AlgebraicGeometry.FormalScheme.Size
public import ReasLib.AlgebraicGeometry.FormalScheme.Affine
public import ReasLib.AlgebraicGeometry.FormalSpectrum.GlobalSections

/-!
# Ideal sheaves and ideals of definition on EGA formal schemes
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry
open AlgebraicGeometry.Spec (structureSheaf)
open TopologicalRing

namespace AlgebraicGeometry.FormalScheme

end AlgebraicGeometry.FormalScheme
