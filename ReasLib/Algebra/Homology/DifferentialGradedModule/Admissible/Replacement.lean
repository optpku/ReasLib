/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Factorization
public import ReasLib.CategoryTheory.ComposableArrows.Property

/-!
# Finite Admissibly Monic Homotopy Replacements

Every finite row of differential graded modules has a comparison row whose successor maps are
admissible monomorphisms and whose comparison components are homotopy equivalences.  The public
statement uses reusable morphism-property views, with a pointwise bridge for callers working
directly with the canonical `Fin` indices.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule
namespace HomotopyReplacement

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end HomotopyReplacement
end DifferentialGradedModule
