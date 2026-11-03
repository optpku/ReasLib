/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids

/-!
# Stacks in groupoids of algebraic spaces

Finite-type algebraic spaces over schemes, with cartesian squares as morphisms,
and their finite-presentation, flat, proper full subcategory are stacks in
groupoids for the fppf topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

end AlgebraicGeometry.AlgebraicSpace.Spaces
