/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence for derived change of scalars

Derived restriction is contravariantly functorial in a DGA homomorphism.  Its identity and
composition comparisons descend from the strict ordinary restriction functors.  The matching
comparisons for derived extension are then the canonical isomorphisms between left adjoints to
the same restriction functor.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]

namespace Derived

variable {A B C : CochainDGAlgebra.{u, v} R}

end Derived

end CochainDGAlgebra.Hom
