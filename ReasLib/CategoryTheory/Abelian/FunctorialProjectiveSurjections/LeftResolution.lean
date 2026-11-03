/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LeftResolution.Basic
public import ReasLib.CategoryTheory.Abelian.FunctorialProjectiveSurjections.Definition

@[expose] public section

/-!
# Projective Surjections from Left Resolutions

This module connects a left resolution by projective objects with the reusable
`HasFunctorialProjectiveSurjections` interface.
-/

namespace CategoryTheory

universe v u

section

variable {C : Type u} [Category.{v} C] [HasFunctorialProjectiveSurjections C]

end

namespace Abelian.LeftResolution

variable {C : Type u} [Category.{v} C]

end Abelian.LeftResolution

end CategoryTheory
