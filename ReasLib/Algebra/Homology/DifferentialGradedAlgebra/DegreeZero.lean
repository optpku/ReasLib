/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative.Category

/-!
# Ordinary algebras as chain differential graded algebras

An ordinary commutative algebra has a canonical chain-DGA model supported in degree zero.  The
underlying complex is Mathlib's single-term complex, and its algebra structure is transported
through the canonical identification in degree zero.  This file also identifies the canonical
zeroth homology algebra of that model with the original algebra.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape HomologicalComplex

universe u v

namespace ChainDGAlgebra

variable (R : Type u) [CommRing R]
variable (S : Type v) [CommRing S] [Algebra R S]

/-- The single-term chain complex underlying an ordinary algebra placed in degree zero. -/
@[stacks 09PN "infrastructure: single-term chain complex of an ordinary algebra"]
noncomputable abbrev degreeZeroComplex : ChainComplex (ModuleCat.{v} R) ℤ :=
  (single (ModuleCat.{v} R) (down ℤ) 0).obj (ModuleCat.of R S)

/-- The canonical identification of degree zero in `degreeZeroComplex R S` with `S`. -/
@[stacks 09PN "infrastructure: degree-zero identification for an ordinary algebra"]
noncomputable def degreeZeroIso :
    (degreeZeroComplex R S).X 0 ≅ ModuleCat.of R S :=
  singleObjXSelf (down ℤ) 0 (ModuleCat.of R S)

namespace Implementation

end Implementation

namespace Implementation

end Implementation

section Maps

variable {S T U : Type v} [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [CommRing U] [Algebra R U]

/-- The chain map between degree-zero complexes induced by an algebra homomorphism. -/
noncomputable def degreeZeroMap (f : S →ₐ[R] T) :
    degreeZeroComplex R S ⟶ degreeZeroComplex R T :=
  (single (ModuleCat.{v} R) (down ℤ) 0).map (ModuleCat.ofHom f.toLinearMap)

namespace Implementation

end Implementation

end Maps

namespace Strict

namespace Implementation

end Implementation

end Strict

namespace Implementation

end Implementation

end ChainDGAlgebra
