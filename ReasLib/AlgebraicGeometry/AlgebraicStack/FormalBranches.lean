/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Residue
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.ResiduePredeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Approximation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Formal branches of an algebraic stack through a finite type point

The formal branches of an algebraic stack `X` through a finite type field-valued
point `x0` are the irreducible components of `Spec(ξ.base)` for any versal
formal object `ξ` of `X` at `x0`, identified across choices of `ξ` by the
homotopy-unique power-series object comparison of minimal primes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- A morphism of complete local `S`-algebras is a power-series extension when
the target is isomorphic to a finite-variable power series ring over the
source, identifying the underlying ring map with the canonical coefficient
inclusion. Source maps `φ : A → A'` are `CompleteLocalSAlgebra.Hom A' A`. -/
def IsPowerSeriesExtension {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A) : Prop :=
  ∃ n : ℕ, ∃ e : A'.carrier ≃+* MvPowerSeries (Fin n) A.carrier,
    e.toRingHom.comp φ.hom = MvPowerSeries.C

/-- A power-series extension is a ring isomorphism to a finite-variable power
series ring carrying the underlying local map to the coefficient inclusion. -/
theorem isPowerSeriesExtension_iff {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A) :
    IsPowerSeriesExtension φ ↔
      ∃ n : ℕ, ∃ e : A'.carrier ≃+* MvPowerSeries (Fin n) A.carrier,
        e.toRingHom.comp φ.hom = MvPowerSeries.C := Iff.rfl

/-- A morphism of complete local `S`-algebras extends the minimal prime of an
irreducible component of `Spec(A)` to that of an irreducible component of
`Spec(A')` when the image of the corresponding minimal prime is the
corresponding minimal prime. -/
def ExtendsMinimalPrime {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier))
    (W : irreducibleComponents (PrimeSpectrum A'.carrier)) : Prop :=
  ∃ p : PrimeSpectrum A.carrier,
    p.asIdeal ∈ minimalPrimes A.carrier ∧
      closure ({p} : Set (PrimeSpectrum A.carrier)) = (Z : Set _) ∧
        ∃ q : PrimeSpectrum A'.carrier,
          q.asIdeal = Ideal.map φ.hom p.asIdeal ∧
            q.asIdeal ∈ minimalPrimes A'.carrier ∧
              closure ({q} : Set (PrimeSpectrum A'.carrier)) = (W : Set _)

/-- Extending a minimal prime unpacks to a pair of minimal primes, one the
image of the other, whose closures are the given irreducible components. -/
theorem extendsMinimalPrime_iff {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier))
    (W : irreducibleComponents (PrimeSpectrum A'.carrier)) :
    ExtendsMinimalPrime φ Z W ↔
      ∃ p : PrimeSpectrum A.carrier,
        p.asIdeal ∈ minimalPrimes A.carrier ∧
          closure ({p} : Set (PrimeSpectrum A.carrier)) = (Z : Set _) ∧
            ∃ q : PrimeSpectrum A'.carrier,
              q.asIdeal = Ideal.map φ.hom p.asIdeal ∧
                q.asIdeal ∈ minimalPrimes A'.carrier ∧
                  closure ({q} : Set (PrimeSpectrum A'.carrier)) =
                    (W : Set _) := Iff.rfl

/-- Morphisms of complete local `S`-algebras are formally homotopic when they
factor through a common power-series cylinder in the sense of formal homotopy. -/
def FormallyHomotopic {A B : CompleteLocalSAlgebra S}
    (φ ψ : CompleteLocalSAlgebra.Hom B A) : Prop :=
  ∃ (r : ℕ) (h : A.carrier →+* MvPowerSeries (Fin r) A.carrier)
    (k : MvPowerSeries (Fin r) A.carrier →+* B.carrier),
    IsLocalHom h ∧ IsLocalHom k ∧
      k.comp MvPowerSeries.C = φ.hom ∧
      k.comp h = ψ.hom ∧
        MvPowerSeries.constantCoeff.comp h = RingHom.id A.carrier

/-- Formal homotopy unpacks to a cylinder factorization through a finite-variable
power series ring. -/
theorem formallyHomotopic_iff {A B : CompleteLocalSAlgebra S}
    (φ ψ : CompleteLocalSAlgebra.Hom B A) :
    FormallyHomotopic φ ψ ↔
      ∃ (r : ℕ) (h : A.carrier →+* MvPowerSeries (Fin r) A.carrier)
        (k : MvPowerSeries (Fin r) A.carrier →+* B.carrier),
        IsLocalHom h ∧ IsLocalHom k ∧
          k.comp MvPowerSeries.C = φ.hom ∧
          k.comp h = ψ.hom ∧
            MvPowerSeries.constantCoeff.comp h = RingHom.id A.carrier := Iff.rfl

variable {X : GroupoidsOver S}  

namespace FormalBranches

end FormalBranches

namespace FormalBranches

end FormalBranches

end AlgebraicGeometry.AlgebraicStack
