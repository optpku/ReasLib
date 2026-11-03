/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift
public import ReasLib.Algebra.Category.DifferentialGraded

/-!
# Differential Graded Enrichment of Differential Graded Modules

For a cochain differential graded algebra `A`, this leaf constructs the
`R`-linear differential graded category of right differential graded
`A`-modules.  The lower `DifferentialGradedCategory` API owns the abstract
enrichment; this file supplies the concrete graded Hom complex of modules.
-/

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

noncomputable section

universe u v

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

end DifferentialGradedModule
