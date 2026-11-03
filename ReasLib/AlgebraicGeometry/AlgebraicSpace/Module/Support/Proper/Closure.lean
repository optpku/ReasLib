/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.Closed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubset.Proper.FiniteUnion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian

/-!
# Proper support of modules under abelian operations

Finite-type quasi-coherent modules whose closed support is proper over a base
are closed under biproducts, extensions, images, cokernels, and quasi-coherent
quotients. Over a locally Noetherian base, coherent modules with this support
condition form a Serre class.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace ClosedSubset Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
