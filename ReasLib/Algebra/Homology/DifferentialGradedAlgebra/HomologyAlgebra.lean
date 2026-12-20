/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative

/-!
# The graded algebra on homology of a chain DGA

This file equips the canonical Mathlib homology modules of a strictly commutative chain DGA with
their nonnegative graded-algebra structure. Multiplication is defined by choosing cycle
representatives and then multiplying them; the public class formula makes the result independent
of that implementation choice.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The degree-`n` canonical homology module of a chain DGA, restricted to natural degrees. -/
abbrev homologyPiece (A : ChainDGAlgebra.{u, v} R) (n : ℕ) : Type v :=
  A.homology (n : ℤ)

set_option backward.privateInPublic true in
/-- An implementation-only choice of a cycle representing a canonical homology class. -/
private def homologyCycleRepresentative (A : ChainDGAlgebra.{u, v} R) (n : ℕ) :
    A.homologyPiece n → A.cycles (n : ℤ) :=
  Function.surjInv <|
    (ModuleCat.epi_iff_surjective (A.homologyπ (n : ℤ))).mp inferInstance

namespace Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

/-- The linear map on degree-`n` homology induced by a chain-DGA homomorphism. -/
noncomputable def homologyLinearMap (f : Hom A B) (n : ℤ) :
    A.homology n →ₗ[R] B.homology n :=
  (HomologicalComplex.homologyMap f.toChainMap n).hom

end Hom

end ChainDGAlgebra
