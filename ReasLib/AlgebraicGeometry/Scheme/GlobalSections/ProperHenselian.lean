/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian
public import ReasLib.Topology.Sheaves.Spectral.GlobalSections

/-!
# Proper morphisms, henselian rings, and sheaves on spectral spaces

This module re-exports scheme pullbacks and proper morphisms alongside the theory of henselian
rings. It also exports the sheaf and spectral-space APIs used in studying global sections over
henselian bases.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

end

end
