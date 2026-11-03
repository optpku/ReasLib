/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StackInSets.Points
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Fiber
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison

/-!
# Reindexing and postcomposition of scheme-valued points

The fibre objects associated to scheme-valued points are compatible with reindexing of
schemes and postcomposition by morphisms of algebraic spaces.
-/

@[expose] public section

-- Exposed constructions reference private proposition-valued laws for their explicit components.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Opposite
open Functor CategoryTheory.CategoryOfElements

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
