/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0193

# Monomorphic maps in a skeleton tower

Monicity of a skeleton counit forces monicity of the following tower transition.  The resulting
objectwise fact is then promoted independently to the natural tower and to every map of an
individual skeleton sequence.  No abelian structure is used in this layer.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton

variable {C : Type u} [Category.{v} C]

namespace Tower

end Tower

variable [∀ n, Truncated.HasSkeletons C n]

namespace Tower.diagram

end Tower.diagram

namespace sequence

end sequence

end CategoryTheory.SimplicialObject.Skeleton
