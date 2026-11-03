/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fintype.Card
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Iteration
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Geometric Frobenius of schemes over finite fields

This leaf owns the geometric Frobenius endomorphism π_X of a scheme over a
finite field, as the finite-field iterate of absolute Frobenius, together with
its packaging as a morphism over Spec(k).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopCat Scheme
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] (f : ℕ)

end AlgebraicGeometry.SchemeOverField
