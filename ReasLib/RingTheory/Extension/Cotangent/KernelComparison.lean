/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.Separable
public import ReasLib.RingTheory.Extension.Cotangent.Surjective
public import ReasLib.RingTheory.LocalRing.Length.ResidueImage

/-!
# Comparison of kernel cotangents with first cotangent homology

For a ring map `Λ → k` to a field, write `k'` for `residueImage Λ k`. Surjectivity of
`Λ → k'` identifies the kernel cotangent with `H1Cotangent Λ k'`, and functoriality of
`H1Cotangent` supplies the comparison map to `H1Cotangent Λ k`. When `A → k` is a
surjective `Λ`-algebra map, the same functoriality supplies the arrow from
`H1Cotangent Λ k` to the kernel cotangent of `A → k`.
-/

@[expose] public section

open scoped TensorProduct
open Algebra.Extension

universe u v w

namespace Algebra.H1Cotangent

/-- The canonical surjective presentation of `residueImage Λ k` over `Λ`. -/
noncomputable abbrev residueImageExtension (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    Extension Λ (residueImage Λ k) :=
  Extension.ofSurjective (Algebra.ofId Λ (residueImage Λ k)) Ideal.Quotient.mk_surjective

end Algebra.H1Cotangent
