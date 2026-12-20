/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative.Category
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable

/-!
# Adjoining a variable to a divided-power chain DGA

This file packages a one-cell extension by its relative mapping property inside the category of
nonnegative strictly commutative chain DGAs with compatible divided powers.  The odd and even
refinements record only the parity of the adjoined degree.  Their coefficient presentations are
derived canonically by comparison with the explicit predifferential models, so an extension never
stores several potentially incoherent coordinate systems.

The differential is therefore never represented by an ordinary ungraded derivation: it is the
differential of an actual `DividedPowerChainAlgebra`, the base inclusion is an actual chain-DGA
homomorphism, and comparison maps preserve multiplication, differentials, and divided powers.

The universal property is therefore the single data owner.  Model-specific files expose the
canonical coefficient equivalences and prove that they preserve multiplication, differential,
the base inclusion, the generator, and divided powers.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

namespace IsCycle

variable  {d : ℕ+}

end IsCycle

namespace Cell

variable  {d : ℕ+}

namespace Comparison

end Comparison

end Cell

namespace Implementation

/-- The zero exponent has admissible weight in every homogeneous coefficient piece. -/
theorem zeroWeightLe (d m : ℕ) : 0 * d ≤ m := by simp

/-- The degree of a coefficient at exponent zero is unchanged. -/
theorem zeroCoefficientDegree (d m : ℕ) : m = m - 0 * d := by simp

/-- The exponent-one weight is admissible in the degree of the variable. -/
theorem oneWeightLe (d : ℕ) : 1 * d ≤ d := by simp

/-- The coefficient of the degree-`d` variable at exponent one lies in base degree zero. -/
theorem oneCoefficientDegree (d : ℕ) : 0 = d - 1 * d := by simp

end Implementation

namespace Odd

/-- The constant coefficient in the degree-`m` odd-variable model. -/
def baseCoeff (A : NonnegGradedAlgebra R) (d m : ℕ) (x : A.piece m) :
    NonnegGradedAlgebra.Adjoin.Odd.Piece A d m :=
  DFinsupp.single ⟨(0 : Fin 2), Implementation.zeroWeightLe d m⟩
    (A.pieceCast (Implementation.zeroCoefficientDegree d m) x)

/-- The coefficient vector representing the odd variable in degree `d`. -/
def generatorCoeff (A : NonnegGradedAlgebra R) (d : ℕ) :
    NonnegGradedAlgebra.Adjoin.Odd.Piece A d d :=
  DFinsupp.single ⟨(1 : Fin 2), Implementation.oneWeightLe d⟩
    (A.pieceCast (Implementation.oneCoefficientDegree d) GradedMonoid.GOne.one)

namespace Extension

variable  {d : ℕ+}

end Extension

end Odd

namespace Even

/-- The constant coefficient in the degree-`m` even-variable model. -/
def baseCoeff (A : NonnegGradedAlgebra R) (d m : ℕ) (x : A.piece m) :
    NonnegGradedAlgebra.Adjoin.Even.Piece A d m :=
  DFinsupp.single ⟨0, Implementation.zeroWeightLe d m⟩
    (A.pieceCast (Implementation.zeroCoefficientDegree d m) x)

/-- The coefficient vector representing the even variable in degree `d`. -/
def generatorCoeff (A : NonnegGradedAlgebra R) (d : ℕ) :
    NonnegGradedAlgebra.Adjoin.Even.Piece A d d :=
  DFinsupp.single ⟨1, Implementation.oneWeightLe d⟩
    (A.pieceCast (Implementation.oneCoefficientDegree d) GradedMonoid.GOne.one)

namespace Extension

variable  {d : ℕ+}

end Extension

end Even

end Adjoin

end DividedPowerChainAlgebra
