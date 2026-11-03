/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.FullyFaithful
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.33.7 (09R9): compactness of the right `B`-module represented by `N`, together with
the canonical self-extension comparisons induced by the left `A`-action, makes derived
tensoring by `N` fully faithful. -/

/- The concrete proof interface separates the regular-object image, compactness, and shifted
self-Hom comparison from the final compact-generator step. -/

