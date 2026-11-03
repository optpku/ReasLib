/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Coherence
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived restriction along opposite DGA maps

This leaf combines the functorial coherence of derived restriction with the canonical
identity and composition laws for opposite cochain-DGA homomorphisms.  It keeps transports
through `CochainDGAlgebra.oppositeFunctor` out of downstream statements about left modules.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory

namespace CochainDGAlgebra.Hom.Derived

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, x} R}

end CochainDGAlgebra.Hom.Derived
