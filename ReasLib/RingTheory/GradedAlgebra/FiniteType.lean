/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.Algebra.Module.Graded.DegreeZero
public import ReasLib.RingTheory.GradedAlgebra.Irrelevant
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite graded pieces over degree zero

This leaf owns the reusable finiteness interface needed by Hilbert and Grothendieck-class
arguments. A graded module piece is an `R`-submodule of the ambient module; the degree-zero
action is supplied by `GradedModule.zeroPieceModule`.
-/

@[expose] public section

universe u v w

namespace GradedModule

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]

end GradedModule

namespace GradedAlgebra

end GradedAlgebra

namespace HomogeneousIdeal

variable {S : Type u} [CommRing S]
variable {σ : Type v} [SetLike σ S] [AddSubgroupClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end HomogeneousIdeal
