/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived.Parametrized
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open DifferentialGradedBimodule

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.33.5 (09LT): specialize an underived adjunction `G ⊣ F` to tensoring by a DG
bimodule and its internal-Hom functor. If both pointwise derived functors are everywhere
defined, their canonical total left and right derived functors remain adjoint. -/

/- The reusable generalization localizes the bimodule parameter itself.  Thus every derived
bimodule `K`, not only one presented by a chosen strict `N`, determines the pointwise
tensor-Hom adjunction. -/

/- The derived tensor-Hom equivalence and its bifunctoriality are reusable independently of
the adjunction structure. -/

/- The concrete adjunction carries the canonical shift-compatible triangulated structure;
downstream shift formulas use Mathlib's adjunction API directly. -/

#check @CategoryTheory.Adjunction.shift_unit_app
#check @CategoryTheory.Adjunction.shift_counit_app
#check @CategoryTheory.Adjunction.derived
