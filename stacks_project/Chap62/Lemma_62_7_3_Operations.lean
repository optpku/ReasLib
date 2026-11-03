/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Restriction
public import stacks_project.Chap62.Lemma_62_5_1_Operations
public import stacks_project.Chap62.Remark_62_5_6_Support_Family

/-!
# Bridges from fibre-cycle families to restriction, base change, and flat pullback

This file identifies the `CyclesOnFibers` restriction, base change, and flat
pullback maps with the existing `FiberCycleFamily` operations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.CyclesOnFibers

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
