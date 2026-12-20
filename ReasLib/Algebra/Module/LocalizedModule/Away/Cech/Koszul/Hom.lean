/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Iso
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Basis
public import ReasLib.Algebra.Homology.CochainComplex.Truncate.Colimit
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Koszul
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Tensor

/-!
# Hom terms for the powered Koszul complex

For a commutative ring `A` and a coefficient module `M`, the degree-`p` Hom
term consists of linear maps from the `(p + 1)`st exterior power of `Fin r → A`
to `M`. Signed complementation of the exterior basis identifies the
`(r - p)`th exterior power with the dual of the `p`th exterior power for
`p ≤ r`. The finite-free tensor–Hom equivalence then identifies the tensor
product of `M` with that complementary exterior power with linear maps from
the `p`th exterior power to `M`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape MonoidalCategory Set
open scoped TensorProduct

noncomputable section

universe u

namespace LocalizedModule.Away.Cech

namespace Koszul

open Alternating

variable {A : Type u} [CommRing A] {r : ℕ}

/-- The degree-`p` term of the contragredient powered-Koszul complex with coefficients in `M`. -/
abbrev homTerm (r : ℕ) (M : ModuleCat A) (p : ℕ) : ModuleCat A :=
  ModuleCat.of A ((⋀[A]^(p + 1) (Fin r → A)) →ₗ[A] M)

/-- The sign of the ordered decomposition of `Fin r` into a subset and its complement. -/
noncomputable def complementSign (s : powersetCard (Fin r) p) : Aˣ :=
  (-1 : Aˣ) ^
    (p * (p - 1) / 2 + ∑ i ∈ s.1, (Finset.Iio i \ s.1).card)

/-- Signed complementary subsets identify the complementary exterior power with the dual
exterior power. -/
noncomputable def complementDualEquiv (p : ℕ) (hp : p ≤ r) :
    ⋀[A]^(r - p) (Fin r → A) ≃ₗ[A] Module.Dual A (⋀[A]^p (Fin r → A)) :=
  (exteriorBasis (r - p)).equiv
    ((exteriorBasis p).dualBasis.unitsSMul complementSign)
    (powersetCard.compl ((Nat.add_sub_of_le hp).trans (Fintype.card_fin r).symm))

/-- Tensoring the signed complementary-dual equivalence with `M` gives the finite-free
self-duality identification with `Hom_A(∧^p(Fin r → A), M)`. -/
noncomputable def homTensorLinearEquiv (M : ModuleCat A) (p : ℕ) (hp : p ≤ r) :
    M ⊗[A] ⋀[A]^(r - p) (Fin r → A) ≃ₗ[A]
      ((⋀[A]^p (Fin r → A)) →ₗ[A] M) :=
  TensorProduct.comm A M (⋀[A]^(r - p) (Fin r → A)) ≪≫ₗ
    (complementDualEquiv p hp).rTensor M ≪≫ₗ
    dualTensorHomEquivOfBasis (exteriorBasis p)

end Koszul

end LocalizedModule.Away.Cech

end
