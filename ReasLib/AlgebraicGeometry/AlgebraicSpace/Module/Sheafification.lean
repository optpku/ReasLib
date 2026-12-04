/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Modules
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Sheafification infrastructure for algebraic-space modules

This module re-exports the setup for module sheaves on the small étale site of an
algebraic space and for restriction from the algebraic space associated to a scheme
to the underlying scheme. It also exposes sheaf composition on slice sites and
the abelian-category theory of sheaves of modules.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
