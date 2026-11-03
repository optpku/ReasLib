/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Bifunctor
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of module-valued cochain complexes

This file totalizes the universe-polymorphic tensor bifunctor for modules.  Unlike the monoidal
tensor product on `ModuleCat`, neither input complex is required to have the carrier universe of
the base ring.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace CochainComplex.TensorProduct

variable {R : Type u} [CommRing R]

end CochainComplex.TensorProduct
