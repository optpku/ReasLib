/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap87.Lemma_87_34_3_Reduction
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.InfinitesimalStages

/-!
# Reduction and infinitesimal-stage compatibility

The legacy reduction accessors remain available to source consumers. The
canonical stage system takes explicit reduction data in its mathematical owner.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

