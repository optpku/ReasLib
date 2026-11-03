/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.IsEpi
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-square criteria for algebra epimorphisms

@stack 04VN

This leaf collects equivalent formulations of `Algebra.IsEpi R S` in terms of the two canonical
maps `S →ₐ[R] S ⊗[R] S` and tensor-square multiplication. It is independent of fibers,
localization, and finiteness hypotheses.
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u v

namespace Algebra.IsEpi

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] [Algebra R S]

/- The pointwise tensor relation is Mathlib's canonical root criterion. -/

end Algebra.IsEpi
