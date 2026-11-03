/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

open scoped TensorProduct

universe u v

namespace MilnorK

/-- The Steinberg generators in the tensor algebra on the additive form of `kˣ`.
Writing the two units as `x` and `y` with `x + y = 1` avoids making a proof-valued
choice of a unit structure on `1 - x`. -/
def steinbergGenerators (k : Type u) [Field k] :
    Set (TensorAlgebra ℤ (Additive kˣ)) :=
  {z | ∃ x y : kˣ, (x : k) + (y : k) = 1 ∧
    z = TensorAlgebra.ι ℤ (Additive.ofMul x) *
      TensorAlgebra.ι ℤ (Additive.ofMul y)}

/-- The two-sided Steinberg ideal in the tensor algebra on `Additive kˣ`. -/
def steinbergIdeal (k : Type u) [Field k] :
    TwoSidedIdeal (TensorAlgebra ℤ (Additive kˣ)) :=
  TwoSidedIdeal.span (steinbergGenerators k)

/-- The graded Milnor K-ring of a field, presented as the tensor algebra on `kˣ`
modulo the two-sided Steinberg ideal. -/
abbrev Ring (k : Type u) [Field k] := (steinbergIdeal k).ringCon.Quotient

/-- The canonical quotient map from the tensor algebra to the Milnor K-ring. -/
def quotientMk (k : Type u) [Field k] :
    TensorAlgebra ℤ (Additive kˣ) →+* Ring k :=
  (steinbergIdeal k).ringCon.mk'

/-- The degree-`n` part of the Milnor K-ring, as the image of the `n`th tensor power. -/
def degree (n : ℕ) (k : Type u) [Field k] : Submodule ℤ (Ring k) :=
  LinearMap.range ((quotientMk k).toIntAlgHom.toLinearMap.comp
    (TensorPower.toTensorAlgebra :
      (⨂[ℤ]^n (Additive kˣ)) →ₗ[ℤ] TensorAlgebra ℤ (Additive kˣ)))

/-- The degree-`n` Milnor K-group of `k`. -/
abbrev Group (n : ℕ) (k : Type u) [Field k] := degree n k

/-- The degree-two Steinberg relations inside `Additive kˣ ⊗[ℤ] Additive kˣ`. -/
def degreeTwoRelations (k : Type u) [Field k] :
    Submodule ℤ (Additive kˣ ⊗[ℤ] Additive kˣ) :=
  Submodule.span ℤ {z | ∃ x y : kˣ, (x : k) + (y : k) = 1 ∧
    z = Additive.ofMul x ⊗ₜ[ℤ] Additive.ofMul y}

/-- The tensor-product presentation of `K₂ᴹ(k)`. -/
abbrev DegreeTwoPresentation (k : Type u) [Field k] :=
  (Additive kˣ ⊗[ℤ] Additive kˣ) ⧸ degreeTwoRelations k

/-- The tensor-power map whose range is the degree-`n` Milnor K-group. -/
def tensorToRing (n : ℕ) (k : Type u) [Field k] :
    (⨂[ℤ]^n (Additive kˣ)) →ₗ[ℤ] Ring k :=
  (quotientMk k).toIntAlgHom.toLinearMap.comp
    (TensorPower.toTensorAlgebra :
      (⨂[ℤ]^n (Additive kˣ)) →ₗ[ℤ] TensorAlgebra ℤ (Additive kˣ))

end MilnorK
