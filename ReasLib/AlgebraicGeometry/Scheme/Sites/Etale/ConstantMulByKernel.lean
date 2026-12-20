/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Kernels

/-!
# Finite limits of constant abelian étale sheaves

The constant abelian presheaf functor on the small étale site preserves finite
limits. Sheafification preserves finite limits as well, so the resulting constant
sheaf functor preserves kernels. The module also defines the multiplication-by-`ℓ`
endomorphism of the coefficient group `ULift (ZMod (ℓ ^ (n + 1)))`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The constant functor into étale abelian presheaves preserves finite limits. -/
instance instPreservesFiniteLimits_constEtaleAbelian (X : Scheme.{u}) :
    PreservesFiniteLimits
      (Functor.const (X.Etale)ᵒᵖ :
        AddCommGrpCat.{u} ⥤ (X.Etale)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  inferInstance

/-- The constant étale abelian sheaf functor preserves finite limits. -/
instance instPreservesFiniteLimits_constantEtaleAbelianSheaf (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}] :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  comp_preservesFiniteLimits
    (Functor.const (X.Etale)ᵒᵖ)
    (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u})

namespace ZEllSheaf

/-- Multiplication by `ℓ` on the coefficient group `ULift (ZMod (ℓ ^ (n + 1)))`. -/
def constantMulBy_coeffNsmul (ℓ n : ℕ) :
    AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) ⟶
      AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) :=
  (ℓ : ℕ) • 𝟙 _

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
