/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import ReasLib.Algebra.Category.ModuleCat.Subobject
public import ReasLib.Algebra.Module.Submodule.Filtration
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.ConvergenceRepresentatives
public import ReasLib.Order.Filtration

/-!
# Filtered Differential Modules as Filtered Differential Objects

This file gives the canonical `ModuleCat` realization of a module with a decreasing submodule
filtration and a filtration-preserving square-zero endomorphism.  It also identifies the
categorical convergence predicates with their submodule representative formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uR uM

namespace ModuleCat.SubmoduleFiltration

variable {R : Type uR} [Ring R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- Package an antitone family of submodules as a filtered object of `ModuleCat R`. -/
@[stacks 012B "filtered ModuleCat object from submodules"]
noncomputable def object (F : ℤ → Submodule R M) (hF : Antitone F) :
    CategoryTheory.DecreasingFilteredObject (ModuleCat.{uM} R) where
  obj := ModuleCat.of R M
  filtration :=
    { toFun := fun p ↦ (ModuleCat.subobjectModule (ModuleCat.of R M)).symm
          (F (OrderDual.ofDual p))
      monotone' := fun _ _ hpq ↦
        (ModuleCat.subobjectModule (ModuleCat.of R M)).symm.monotone (hF hpq) }

end ModuleCat.SubmoduleFiltration

namespace ModuleCat.FilteredDifferentialObject

variable {R : Type uR} [Ring R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace Homology.Convergence

end Homology.Convergence

namespace Homology.Filtration

end Homology.Filtration

namespace Homology.Convergence

end Homology.Convergence

end ModuleCat.FilteredDifferentialObject
