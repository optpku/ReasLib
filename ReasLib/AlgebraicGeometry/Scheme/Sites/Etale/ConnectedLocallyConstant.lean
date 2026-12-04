/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Topology.Connected.Basic
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic

/-!
# Locally constant sheaves on connected schemes

This module re-exports the small étale site, module-valued sheaves, connectedness, and
the site-theoretic definition of local constancy by trivializations on covers of slice sites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u w

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf
