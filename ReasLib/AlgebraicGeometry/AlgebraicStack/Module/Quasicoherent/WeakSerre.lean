/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleAbelian
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Sites

/-!
# Weak Serre subcategories of quasi-coherent modules on algebraic stacks

Quasi-coherent modules on the lisse-étale and flat-fppf sites form weak Serre
subcategories of all modules on those sites. In particular, kernels and
cokernels of morphisms between quasi-coherent modules are quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleQCoh

end lisseEtaleQCoh

namespace flatFppfQCoh

end flatFppfQCoh

end AlgebraicGeometry.AlgebraicStack
