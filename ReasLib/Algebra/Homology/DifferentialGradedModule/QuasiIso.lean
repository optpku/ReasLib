/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Homology and Quasi-isomorphisms in the DG Homotopy Category

The underlying-complex functor descends from right differential graded modules to their homotopy
category.  Composing it with Mathlib's homotopy-category homology functors gives the canonical
degreewise homology API and the associated quasi-isomorphism predicate.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Homotopy

end Homotopy

namespace QuasiIso

end QuasiIso

end DifferentialGradedModule
