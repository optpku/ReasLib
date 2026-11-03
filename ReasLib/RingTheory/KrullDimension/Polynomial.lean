/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.RingTheory.KrullDimension.Integral

@[expose] public section

/-!
# Krull Dimension of Polynomial Algebras

This leaf records polynomial-algebra dimension formulae, including the
closed-point local dimension of affine space and the dimension transported by
finite injective polynomial normalizations.
-/

universe u v w

namespace MvPolynomial

variable {k : Type u} [Field k] {ι : Type v} [Finite ι]

end MvPolynomial

namespace RingHom.IsIntegral

end RingHom.IsIntegral

namespace MvPolynomial.AlgHom

end MvPolynomial.AlgHom
