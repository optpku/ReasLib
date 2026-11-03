/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Left
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.RingTheory.Sequence.Koszul.Power
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived factorization for exact-power Koszul complexes

This leaf packages the objects and maps in the factorization of a powered Koszul transition
through `K_n ⊗[R] K_t`.  Exact-power Koszul chain algebras are first embedded into integer-graded
cochain DGAs.  All left module structures are then obtained by restriction of scalars along named
DGA homomorphisms, and passage to the derived category uses the canonical left-module functor.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex.Derived

variable {R : Type u} [CommRing R]

end KoszulComplex.Derived
