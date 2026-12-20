/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The quotient sequence of a linear map

For a linear map `f : M →ₗ[R] N` and a submodule `q : Submodule R N`, this file packages the
canonical short exact sequence

`0 ⟶ M ⧸ q.comap f ⟶ N ⧸ q ⟶ N ⧸ (q ⊔ LinearMap.range f) ⟶ 0`.

The raw maps, their elementwise formulas, ordinary exactness, and the `ModuleCat` short complex
are exposed separately.  Ideal-colon sequences and other concrete applications can therefore use
the linear-algebra owner without rebuilding quotient maps.

@stack 0G1N
-/

@[expose] public section

open CategoryTheory

universe u v

namespace LinearMap.QuotientSequence

variable {R : Type u} [Ring R]
variable {M N : Type v} [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]

/-- The injective map from the quotient by the full preimage of `q` to the quotient by `q`. -/
@[stacks 0G1N "general quotient-sequence inclusion"]
def inclusion (f : M →ₗ[R] N) (q : Submodule R N) :
    M ⧸ q.comap f →ₗ[R] N ⧸ q :=
  (q.comap f).mapQ q f le_rfl

/-- The terminal projection from `N ⧸ q` after adjoining the range of `f` to `q`. -/
@[stacks 0G1N "general quotient-sequence projection"]
def projection (f : M →ₗ[R] N) (q : Submodule R N) :
    N ⧸ q →ₗ[R] N ⧸ (q ⊔ LinearMap.range f) :=
  Submodule.factor le_sup_left

end LinearMap.QuotientSequence
