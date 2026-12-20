/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.FinitePartDecomposition
public import ReasLib.RingTheory.Etale.Neighborhood
public import ReasLib.RingTheory.LocalRing.Product
public import ReasLib.RingTheory.QuasiFinite.FiniteType

@[expose] public section

/-!
# Criteria for henselian local rings

This leaf records the factorization, etale-neighborhood, finite-algebra, and
finite-type splitting formulations of henselianity.  It deliberately uses the
neutral owners for neighborhoods, local-product decompositions, fibers, and
finite-part decompositions.  The source-facing 04GG aggregate is retained as a
`List.TFAE`, while named equivalences are the intended downstream interface.

The aggregate criteria quantify target algebras in the universe of the base
ring.  A proposition cannot itself quantify over arbitrary Lean universe
levels; the source-universe-polymorphic outcome theorems below carry the
target universe explicitly.
-/

universe u v

open IsLocalRing Polynomial

namespace HenselianLocalRing.Criteria

variable (R : Type u) [CommRing R] [IsLocalRing R]

namespace Root

/-- Stacks Lemma 10.153.3 (tag `04GG`): every simple root of an arbitrary
residue polynomial lifts to a root over the local ring. -/
@[stacks 04GG "arbitrary simple-root lifting"]
def simpleLift : Prop :=
  ∀ f : R[X], ∀ a : ResidueField R,
    aeval a f = 0 →
    aeval a f.derivative ≠ 0 →
    ∃ x : R, f.IsRoot x ∧ residue R x = a

end Root

namespace Factorization

/-- Stacks Lemma 10.153.3 (tag `04GG`): coprime factorizations of monic
residue polynomials lift to factorizations of the original monic polynomial. -/
@[stacks 04GG "monic coprime factorization lifting"]
def monicCoprimeLift : Prop :=
  ∀ f : R[X], f.Monic →
    ∀ g h : (ResidueField R)[X],
      f.map (residue R) = g * h →
      IsCoprime g h →
      ∃ g' h' : R[X],
        f = g' * h' ∧
        g'.map (residue R) = g ∧
        h'.map (residue R) = h

/-- Stacks Lemma 10.153.3 (tag `04GG`): monic coprime factorization lifting
can preserve the degree of the selected factor. -/
@[stacks 04GG "monic coprime factorization lifting with degree"]
def monicCoprimeLiftWithDegree : Prop :=
  ∀ f : R[X], f.Monic →
    ∀ g h : (ResidueField R)[X],
      f.map (residue R) = g * h →
      IsCoprime g h →
      ∃ g' h' : R[X],
        f = g' * h' ∧
        g'.map (residue R) = g ∧
        h'.map (residue R) = h ∧
        g'.natDegree = g.natDegree

/-- Stacks Lemma 10.153.3 (tag `04GG`): coprime factorizations of arbitrary
residue polynomials lift to factorizations over the local ring. -/
@[stacks 04GG "coprime factorization lifting"]
def coprimeLift : Prop :=
  ∀ f : R[X],
    ∀ g h : (ResidueField R)[X],
      f.map (residue R) = g * h →
      IsCoprime g h →
      ∃ g' h' : R[X],
        f = g' * h' ∧
        g'.map (residue R) = g ∧
        h'.map (residue R) = h

/-- Stacks Lemma 10.153.3 (tag `04GG`): arbitrary coprime factorization
lifting can preserve the degree of a selected nonzero residue factor. -/
@[stacks 04GG "coprime factorization lifting with degree"]
def coprimeLiftWithDegree : Prop :=
  ∀ f : R[X],
    ∀ g h : (ResidueField R)[X],
      g ≠ 0 →
      f.map (residue R) = g * h →
      IsCoprime g h →
      ∃ g' h' : R[X],
        f = g' * h' ∧
        g'.map (residue R) = g ∧
        h'.map (residue R) = h ∧
        g'.degree = g.degree

end Factorization

namespace Etale

/-- Stacks Lemma 10.153.3 (tag `04GG`): every etale neighborhood of the
closed point with unchanged residue field admits a retraction to `R`. -/
@[stacks 04GG "etale neighborhood retraction"]
def hasRetraction : Prop :=
  ∀ U : PrimeSpectrum.EtaleNeighborhood.{u, u} (closedPoint R),
    Nonempty (U.carrier →ₐ[R] R)

/-- Stacks Lemma 10.153.3 (tag `04GG`): an etale-neighborhood retraction is
unique when it pulls the maximal ideal back to the selected point. -/
@[stacks 04GG "unique etale neighborhood retraction"]
def hasUniqueRetraction : Prop :=
  ∀ U : PrimeSpectrum.EtaleNeighborhood.{u, u} (closedPoint R),
    ∃! τ : U.carrier →ₐ[R] R,
      U.point.asIdeal = Ideal.comap τ.toRingHom (maximalIdeal R)

end Etale

namespace Finite

/-- Stacks Lemma 10.153.3 (tag `04GG`): every module-finite algebra over `R`
is a product of local rings. -/
@[stacks 04GG "finite algebra local-product criterion"]
def localProduct : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
    IsLocalRing.isProduct S

/-- Stacks Lemma 10.153.3 (tag `04GG`): every module-finite algebra over `R`
is a finite product of local rings. -/
@[stacks 04GG "finite algebra finite-local-product criterion"]
def finiteLocalProduct : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
    IsLocalRing.isFiniteProduct S

end Finite

namespace FiniteType

/-- Stacks Lemma 10.153.3 (tag `04GG`): every finite-type algebra over `R`
splits into a module-finite part and a remainder with no quasi-finite point
over the closed point. -/
@[stacks 04GG "finite-type splitting without quasi-finite points"]
def splitFiniteNonQuasiFinite : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
    ∃ D : Algebra.FinitePartDecomposition R S,
      D.noQuasiFinitePoints (closedPoint R)

/-- Stacks Lemma 10.153.3 (tag `04GG`): every finite-type algebra over `R`
splits into a module-finite part and a remainder with positive-dimensional
minimal-prime components in the closed fiber. -/
@[stacks 04GG "finite-type splitting with positive-dimensional fiber"]
def splitFinitePositiveFiber : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
    ∃ D : Algebra.FinitePartDecomposition R S,
      D.positiveDimensionalFiber (closedPoint R)

end FiniteType

namespace QuasiFinite

/-- Stacks Lemma 10.153.3 (tag `04GG`): every finite-type quasi-finite
algebra over `R` splits into a module-finite part and a remainder with
subsingleton closed fiber. -/
@[stacks 04GG "quasi-finite splitting with zero fiber"]
def splitFiniteZeroFiber : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S],
    Algebra.FiniteType.QuasiFinite R S →
      ∃ D : Algebra.FinitePartDecomposition R S,
        D.subsingletonFiber (closedPoint R)

end QuasiFinite

namespace Root

end Root

namespace Factorization

end Factorization

namespace Etale

end Etale

namespace Finite

end Finite

namespace FiniteType

end FiniteType

namespace QuasiFinite

end QuasiFinite

end HenselianLocalRing.Criteria
