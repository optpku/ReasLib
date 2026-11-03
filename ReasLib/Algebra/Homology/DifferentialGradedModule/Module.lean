/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Indexing

/-!
# Right Differential Graded Modules

This leaf owns right modules over a cochain differential graded algebra and
their ordinary category.  Enrichment and shifts live in separate leaves.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace DifferentialGradedModule

variable {A : CochainDGAlgebra R}

namespace Hom

end Hom

end DifferentialGradedModule
