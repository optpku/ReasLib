/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import ReasLib.RingTheory.DividedPowers.Tate
public import ReasLib.RingTheory.Ideal.FiniteGeneration.PowerFamily
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.RingTheory.Sequence.Koszul.Power
import Mathlib.Tactic.CrossRefAttribute

/-!
# Powered Koszul--Tate approximations

This file gives the powered Koszul exterior DGA its reusable divided-power interface. Exact
exponents own the mathematical stages and transitions; the zero-based sequential functor has
stage `j` equal to exact exponent `j + 1`. The canonical augmentation identifies zeroth Koszul
homology with the corresponding finite-power quotient.

The approximation owner specializes a Tate resolution with no degree-zero variables. It retains
the two Koszul comparison maps, the canonical augmentation triangle, the transition triangle, and
the induced map between finite-power quotients on zeroth homology. Its existence is theorem data:
no public definition chooses an approximation from that existence statement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u x

variable {R : Type u} [CommRing R]

namespace KoszulComplex.ChainDGA

end KoszulComplex.ChainDGA

namespace KoszulComplex.PowerQuotient

/-- The canonical polynomial presentation with no variables of a quotient by a family of fixed
powers. -/
@[stacks 0GZ4 "constant polynomial presentation of a power-family quotient"]
def presentation {ι : Type u} (f : ι → R) (n : ℕ) :
    MvPolynomial Empty R →ₐ[R] R ⧸ Ideal.powerSpan f n :=
  (Ideal.Quotient.mkₐ R (Ideal.powerSpan f n)).comp
    (MvPolynomial.isEmptyAlgEquiv R Empty).toAlgHom

end KoszulComplex.PowerQuotient

namespace KoszulComplex.DP

namespace Canonical

variable {ι : Type u} [Finite ι]

namespace Internal

/-- The linearly ordered coordinate model required internally by mathlib's exterior-power basis. -/
abbrev OrderedCoordinateIndex (ι : Type u) [Finite ι] :=
  Fin (Nat.card ι)

/-- The ordered basis used internally to define the exterior-monomial formula. -/
noncomputable def orderedCoordinateBasis :
    Module.Basis (OrderedCoordinateIndex ι) R (ι → R) :=
  (Pi.basisFun R ι).reindex (Finite.equivFin ι)

/-- Indices for the standard exterior-monomial basis of the positive even part of a Koszul
algebra.  An index records a positive even degree and a subset of the finite-ordinal
coordinates of the degree-one generators. -/
abbrev BasisIndex (ι : Type u) [Finite ι] :=
  Σ d : ℕ, Set.powersetCard (OrderedCoordinateIndex ι) (2 * (d + 1))

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

namespace Reindex

end Reindex

end Canonical

namespace System

variable {ι : Type u} [Finite ι] {f : ι → R}

end System

end KoszulComplex.DP

namespace KoszulComplex.Tate

open KoszulComplex.DP

variable {ι : Type u} [Finite ι] {f : ι → R}

namespace FromKoszul

end FromKoszul

namespace Comparison

end Comparison

namespace ToKoszul

end ToKoszul

namespace Approximation

variable  {n : ℕ+}

end Approximation

end KoszulComplex.Tate
