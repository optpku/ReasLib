/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Presentable.Finite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.FilteredColimit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FppfSite.QuasiCompact

/-!
# Finitely presented modules on quasi-compact and quasi-separated algebraic stacks

Hom from a finitely presented module sheaf commutes with filtered colimits of
arbitrary module sheaves, and with filtered colimits of quasi-coherent modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.GroupoidsOver.QCoh

open AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.GroupoidsOver.QCoh
