/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Dual numbers and the special fibre

For a commutative `k`-algebra `A`, `DualNumber.algebraMapOfAlgebra` extends the
coefficient map from `k` to `A` to a `k`-algebra map of dual numbers. It sends the
square-zero generator to the square-zero generator. `DualNumber.quotEps A` is the
special fibre, formed by quotienting the dual numbers over `A` by the ideal generated
by that element.
-/

@[expose] public section

noncomputable section

universe u

open TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

/-- The canonical `k`-algebra map `DualNumber k → DualNumber A` sending `ε` to `ε`,
induced by `algebraMap k A`. -/
def algebraMapOfAlgebra (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    DualNumber k →ₐ[k] DualNumber A :=
  lift ⟨(Algebra.ofId k (DualNumber A), (eps : DualNumber A)),
    eps_mul_eps, fun _ ↦ commute_eps_left _⟩

/-- The special fibre `DualNumber A ⧸ (ε)` of the trivial dual-number extension. -/
abbrev quotEps (A : Type u) [CommRing A] : Type u :=
  DualNumber A ⧸ Ideal.span {(eps : DualNumber A)}

end DualNumber
