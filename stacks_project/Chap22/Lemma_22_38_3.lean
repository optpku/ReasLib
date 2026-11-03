/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.CountableGeneration
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

universe u v

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)
variable (hA : A.HasCountableCohomology)

/- Lemma 22.38.3 (0CRM): for a DGA with countable cohomology, a derived module has
countable cohomology in every degree exactly when it is a sequential homotopy colimit of
compact objects. -/

/- The DGA-specific theorem is obtained from the reusable compact weak-generator criterion by
using the regular derived module and identifying its shifted represented Hom types with
cohomology. -/

