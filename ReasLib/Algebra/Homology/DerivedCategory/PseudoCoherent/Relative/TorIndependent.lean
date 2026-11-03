/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteStability
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-independent base change for relative pseudo-coherence

The source-facing base-change object is written using the explicit derived extension functor.
The Tor-independence input is the bundled `ModuleCat.Tor.IsIndependent` predicate, so this leaf
does not depend on a chapter-local algebra abbreviation.

@stack 067A
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace CategoryTheory.DerivedCategory

-- Local instance justification (instance diamond): use the right tensor-factor algebra only for
-- this Tor-independent base-change comparison.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

local notation "Aprime" => A ⊗[R] R'

end CategoryTheory.DerivedCategory

end
