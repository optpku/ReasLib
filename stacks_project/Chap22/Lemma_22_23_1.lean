/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.DeltaFunctor
import StacksCheckRecall

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Pretriangulated

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/- Lemma 22.23.1 (09L0): the canonical functor from right differential graded modules over a DG
algebra to their derived category is a delta functor. -/

/- The underlying functor is the canonical localization `Derived.fromModules A`. -/

/- Its connecting morphism is the mapping-cone boundary of a short exact DG-module sequence. -/

/- The owner exposes naturality and distinguishedness independently for downstream use. -/

