/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.TensorProduct.TorIndependent
import StacksCheckRecall

open Algebra.CotangentComplex
open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

universe u

/- Lemma 92.15.1. The scalar-extended standard cotangent complexes represent
   the two derived extensions, and tensor associativity identifies them with
   `L_{A/R} ⊗[R] B` and `L_{B/R} ⊗[R] A`. -/

