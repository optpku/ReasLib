/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Connected.Clopen
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Points
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Gluing rational points and Picard pullback

This module re-exports evaluation of structure sheaves at rational points in the setting of
identifying two points, together with pullback on Picard groups of schemes. It also exports
proper morphisms, clopen subsets, and short complexes of abelian groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Sheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
