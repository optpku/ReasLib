/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Algebra.ResidueImage
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Length comparison along a possibly non-local base

The image field `residueImage Λ k` is `Λ ⧸ ker(algebraMap Λ k)`. For a local
`Λ`-algebra `A`, module length over `Λ` and over `A` differ by the degree of the
residue field of `A` over the image field.
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace Algebra

variable {Λ : Type u} {k : Type v} [CommRing Λ] [Field k] [Algebra Λ k]

/-- A surjective map `Λ → k` identifies `residueImage Λ k` with `k`. -/
noncomputable def residueImage.algEquivOfSurjective
    (hsurj : Function.Surjective (algebraMap Λ k)) :
    residueImage Λ k ≃ₐ[Λ] k :=
  Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId Λ k) hsurj

/-- For a local base ring, the image field is its residue field. -/
def residueImage.equivResidueField [IsLocalRing Λ] [IsLocalHom (algebraMap Λ k)]
    [Algebra.IsIntegral Λ k] :
    residueImage Λ k ≃ₐ[Λ] ResidueField Λ :=
  (Ideal.quotientEquivAlgOfEq Λ
    (eq_maximalIdeal (ker_algebraMap_isMaximal_of_isIntegral Λ k)) :
    residueImage Λ k ≃ₐ[Λ] ResidueField Λ)

end Algebra

namespace IsLocalRing

open Algebra

end IsLocalRing
