/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex

/-!
# Change of scalars in exterior-power comparisons

For the exterior-power comparison of short exact sequences, this module
constructs tensor-product maps along a ring homomorphism `φ : R₁ →+* R₂`.
Two maps into modules with scalars restricted along `φ` induce a
`φ`-semilinear map from the tensor product over `R₁` to the tensor product over
`R₂`. The same map is packaged as a morphism of `R₁`-modules by restricting
scalars on the target tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Module.Determinant TensorProduct

noncomputable section

universe u

namespace CategoryTheory.ShortComplex.ShortExact.ExteriorComparison

variable {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
variable {S₁ : ShortComplex (ModuleCat.{u} R₁)}
variable {S₂ : ShortComplex (ModuleCat.{u} R₂)}
variable {N₁ : ModuleCat.{u} R₁} {N₂ : ModuleCat.{u} R₂}

/-- The semilinear tensor-product function obtained by applying two scalar-change morphisms. -/
noncomputable def tensorMapFun (φ : R₁ →+* R₂)
    {A₁ B₁ : ModuleCat.{u} R₁} {A₂ B₂ : ModuleCat.{u} R₂}
    (fA : A₁ ⟶ (ModuleCat.restrictScalars φ).obj A₂)
    (fB : B₁ ⟶ (ModuleCat.restrictScalars φ).obj B₂) :
    A₁ ⊗[R₁] B₁ →ₛₗ[φ] A₂ ⊗[R₂] B₂ :=
  TensorProduct.map
    ((ModuleCat.semilinearMapAddEquiv φ A₁ A₂).symm fA)
    ((ModuleCat.semilinearMapAddEquiv φ B₁ B₂).symm fB)

/-- The categorical tensor-product map obtained by applying two scalar-change morphisms. -/
noncomputable def tensorMap (φ : R₁ →+* R₂)
    {A₁ B₁ : ModuleCat.{u} R₁} {A₂ B₂ : ModuleCat.{u} R₂}
    (fA : A₁ ⟶ (ModuleCat.restrictScalars φ).obj A₂)
    (fB : B₁ ⟶ (ModuleCat.restrictScalars φ).obj B₂) :
    ModuleCat.of R₁ (A₁ ⊗[R₁] B₁) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of R₂ (A₂ ⊗[R₂] B₂)) :=
  ModuleCat.semilinearMapAddEquiv φ
    (ModuleCat.of R₁ (A₁ ⊗[R₁] B₁)) (ModuleCat.of R₂ (A₂ ⊗[R₂] B₂))
    (tensorMapFun φ fA fB)

end CategoryTheory.ShortComplex.ShortExact.ExteriorComparison

end
