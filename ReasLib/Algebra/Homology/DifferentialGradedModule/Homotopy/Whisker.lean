/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Operations on Homotopies of Differential Graded Module Maps

Concrete homotopies of DG-module maps are closed under addition and under composition on either
side.  These operations are the reusable interface needed to assemble contractions of direct
sum decompositions without exposing graded-Hom degree casts at every call site.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule
namespace Homotopy

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end Homotopy
end DifferentialGradedModule
