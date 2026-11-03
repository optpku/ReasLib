/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import ReasLib.RingTheory.GradedAlgebra.FiniteType
public import ReasLib.RingTheory.GradedAlgebra.Irrelevant
public import ReasLib.RingTheory.Polynomial.Numerical.Closure
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Grothendieck classes of graded pieces

The graded pieces of a finite graded module define a function with values in the Grothendieck
group of finite modules over the degree-zero subalgebra. For a Noetherian graded algebra,
generation in degree one makes this class function a numerical polynomial.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.ModuleCat.K0

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]

include 𝒜 ℳ

/-
API design: `gradedPieceClass` is the base data owner.  It uses the existing `finiteClass` carrier,
the shared degree-zero module structure, and canonical finite-piece infrastructure; no `Data`
wrapper or caller-facing `letI` is exposed.  `gradedPieceClass_of_isNoetherian` is the one derived data owner
for a Noetherian ambient algebra; degree-one hypotheses appear only in the numerical-polynomial
theorem where they contribute mathematical content.
-/

/-
API design: the periodic-polynomial chapter result has only Noetherianity, not a chosen
degree-one span.  This derived owner uses the generic Noetherian-to-finite-type bridge and keeps
that derivation internal, so consumers never reconstruct a finite-type instance.
-/

end CategoryTheory.ModuleCat.K0
