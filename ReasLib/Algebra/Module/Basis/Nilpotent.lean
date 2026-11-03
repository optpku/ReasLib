/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.RingTheory.Ideal.Tensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Basis lifting across nilpotent quotients

This leaf owns the universe-polymorphic basis-lifting criterion in terms of injectivity of ideal
tensor multiplication.  The same-universe first-`Tor` formulation is retained as a source-facing
bridge.  The source family and its chosen quotient basis stay explicit.
-/

@[expose] public section

universe u v w

namespace Module.Basis.Nilpotent

variable {R : Type u} [CommRing R]
variable {A : Type w}

section Tensor

variable {M : Type v} [AddCommGroup M] [Module R M]

end Tensor

section Tor

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

variable {M : Type u} [AddCommGroup M] [Module R M]

end Tor

end Module.Basis.Nilpotent
