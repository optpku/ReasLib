/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Exact.Prod

/-!
# Conormal sequences for algebra presentations

@stack 07EW
@stack 07EX

This leaf records reusable exact sequences obtained from composable algebra
presentations. It also provides the stable form obtained by adding the same
free summand to the first two terms.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Algebra.Generators.Cotangent

variable {R : Type u} {A : Type v} {C : Type w}
variable [CommRing R] [CommRing A] [CommRing C]
variable [Algebra R A] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
variable {ι : Type x} {m : ℕ}

end Algebra.Generators.Cotangent
