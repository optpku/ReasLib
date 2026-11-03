/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Restriction
public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Sheaves.OpenCover.Gluing

/-!
# Descent data for sheaves of modules on an open family

This module specializes the neutral `C`-valued open-family formalism to sheaves of modules over a
ring sheaf.  It owns the module-linear overlap cocycle, realization predicate, and the canonical
`ModuleSheafOpenCover.Gluing` category.  Covering hypotheses occur only in descent constructions,
not in the local compatibility datum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open CategoryTheory.Presheaf
open TopologicalSpace.Opens
open SheafOfModules.OpenSubset.Restriction

noncomputable section

universe w u

section

variable {X : TopCat.{w}} {ι : Type u} {U : ι → Opens X}

namespace ModuleSheafOpenCover

variable (𝒪 : TopCat.Sheaf RingCat X)

variable {𝒪 : TopCat.Sheaf RingCat X} {U : ι → Opens X}

end ModuleSheafOpenCover

namespace ModuleSheafOpenCover

variable {𝒪 : TopCat.Sheaf RingCat.{w} X}
variable {U : ι → Opens X}

namespace Gluing

end Gluing

end ModuleSheafOpenCover

end
