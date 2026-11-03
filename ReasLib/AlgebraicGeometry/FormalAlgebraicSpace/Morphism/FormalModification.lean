/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSurjective
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Formal modifications of locally Noetherian formal algebraic spaces

A formal modification is proper, rig-étale, and rig-surjective, and its
relative diagonal satisfies the adic complete-DVR lifting condition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace FormalModification

end FormalModification

end AlgebraicGeometry.FormalAlgebraicSpace
