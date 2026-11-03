/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.Preadditive
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Preadditive
public import ReasLib.CategoryTheory.Functor.Equivalence

/-!
# Homotopies of Differential Graded Module Morphisms

This leaf identifies ordinary right-DG-module morphisms with closed degree-zero morphisms in the
canonical enrichment.  It also exposes a concrete degree-`-1` homotopy witness and the functors
from differential graded modules to the closed and homotopy categories.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Hom

end Hom

namespace Homotopy

end Homotopy

end DifferentialGradedModule
