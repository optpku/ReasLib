/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely Generated Tensor Stages

This leaf records the finite-stage descent intrinsic to tensor products of
algebras over a field.  The primary object is a pair of finitely generated
subalgebras and its canonical map into the ambient tensor product.  The
source-facing reducedness, zero-divisor, and idempotent consequences are
separate propositions, so later users can reuse the underlying finite-stage
API without inheriting a particular obstruction.

@stack 00I3
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct

/-- Tag 00I3: a finite tensor stage is a pair of finitely generated subalgebras. -/
@[stacks 00I3 "finite tensor stage owner"]
structure FGSubalgebraPair (k : Type u) (R : Type v) (S : Type w)
    [CommSemiring k] [CommSemiring R] [CommSemiring S]
    [Algebra k R] [Algebra k S] where
  /-- The finitely generated subalgebra of the left tensor factor. -/
  left : Subalgebra k R
  /-- The finitely generated subalgebra of the right tensor factor. -/
  right : Subalgebra k S
  /-- Finite generation of the left stage. -/
  leftFG : left.FG
  /-- Finite generation of the right stage. -/
  rightFG : right.FG

namespace FGSubalgebraPair

/-- The canonical map from a finite tensor stage to the ambient tensor product. -/
@[stacks 00I3 "finite tensor stage owner"]
def map {k : Type u} {R : Type v} {S : Type w}
    [CommSemiring k] [CommSemiring R] [CommSemiring S]
    [Algebra k R] [Algebra k S]
    (T : FGSubalgebraPair k R S) :
    T.left ⊗[k] T.right →ₐ[k] R ⊗[k] S :=
  Algebra.TensorProduct.map T.left.val T.right.val

end FGSubalgebraPair

end Algebra.TensorProduct
