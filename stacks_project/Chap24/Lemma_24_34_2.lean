/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Equivalence
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DifferentialGradedCategory DifferentialGradedModule

noncomputable section

universe u v

namespace CochainDGAlgebra.Hom.Derived

section

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 24.34.2 (tag 0GZF), reusable algebraic core: the canonical derived equivalence
restricts to the two full subcategories once quasi-coherence is identified under extension.
The source specialization still needs sheaf-DGA extension and that property equality. -/

/- The ambient equivalence has derived extension of scalars as its forward functor. -/

end

end CochainDGAlgebra.Hom.Derived
