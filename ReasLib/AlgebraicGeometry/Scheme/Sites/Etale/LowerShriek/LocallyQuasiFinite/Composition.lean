/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pullback

/-!
# Mixed composition comparison for locally quasi-finite lower shriek

For composable scheme maps `f' : X ⟶ Y'` and `g : Y' ⟶ Y` with `f'` and
`f' ≫ g` locally quasi-finite and `g` separated and locally of finite type,
finite-support formal sums on `X_V` determine a presheaf map
`c : f_{p!} ⟶ g_* f'_{p!}`, which sheafifies to `c^# : f_! ⟶ g_* f'_!` and
factors uniquely through `g_! ⊂ g_*` as `c' : f_! ⟶ g_! ∘ f'_!`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale.FiniteSupport
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y' Y : Scheme.{u}} (f' : X ⟶ Y') (g : Y' ⟶ Y)
variable [LocallyQuasiFinite f'] [LocallyOfFiniteType f']
variable [LocallyQuasiFinite (f' ≫ g)] [LocallyOfFiniteType (f' ≫ g)]
variable [IsSeparated g] [LocallyOfFiniteType g]

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private proof to the public comparison.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private proof to the public comparison.

-- Local declaration justification (metaprogramming implementation): the comparison uses
-- its private support-membership and naturality proofs.

-- Local declaration justification (metaprogramming implementation): the comparison uses
-- its private support-membership and naturality proofs.

section openImmersion

variable {X₁ Y₁' : Scheme.{u}} (a : X₁ ⟶ X) (f₁' : X₁ ⟶ Y₁') (j' : Y₁' ⟶ Y')
variable (h_cart : IsPullback a f₁' f' j')
variable [IsOpenImmersion a] [IsOpenImmersion j']
variable [LocallyQuasiFinite f₁'] [LocallyOfFiniteType f₁']
variable [LocallyQuasiFinite (f₁' ≫ j' ≫ g)] [LocallyOfFiniteType (f₁' ≫ j' ≫ g)]
variable [LocallyQuasiFinite (a ≫ f' ≫ g)] [LocallyOfFiniteType (a ≫ f' ≫ g)]
variable [IsSeparated (j' ≫ g)] [LocallyOfFiniteType (j' ≫ g)]

end openImmersion

section baseChange

variable {X₁ Y₁' Y₁ : Scheme.{u}}
variable (f₁' : X₁ ⟶ Y₁') (g₁ : Y₁' ⟶ Y₁) (b : Y₁ ⟶ Y)
variable (b' : Y₁' ⟶ Y') (a : X₁ ⟶ X)
variable (h_upper : IsPullback a f₁' f' b') (h_lower : IsPullback b' g₁ g b)
variable [LocallyQuasiFinite f₁'] [LocallyOfFiniteType f₁']
variable [LocallyQuasiFinite (f₁' ≫ g₁)] [LocallyOfFiniteType (f₁' ≫ g₁)]
variable [IsSeparated g₁] [LocallyOfFiniteType g₁]

end baseChange

section separated

variable [IsSeparated f']

end separated

section openImmersion

variable {X₁ Y₁' : Scheme.{u}} (a : X₁ ⟶ X) (f₁' : X₁ ⟶ Y₁') (j' : Y₁' ⟶ Y')
variable (h_cart : IsPullback a f₁' f' j')
variable [IsOpenImmersion a] [IsOpenImmersion j']
variable [LocallyQuasiFinite f₁'] [LocallyOfFiniteType f₁']
variable [LocallyQuasiFinite (f₁' ≫ j' ≫ g)] [LocallyOfFiniteType (f₁' ≫ j' ≫ g)]
variable [LocallyQuasiFinite (a ≫ f' ≫ g)] [LocallyOfFiniteType (a ≫ f' ≫ g)]
variable [IsSeparated (j' ≫ g)] [LocallyOfFiniteType (j' ≫ g)]

end openImmersion

section baseChange

variable {X₁ Y₁' Y₁ : Scheme.{u}}
variable (f₁' : X₁ ⟶ Y₁') (g₁ : Y₁' ⟶ Y₁) (b : Y₁ ⟶ Y)
variable (b' : Y₁' ⟶ Y') (a : X₁ ⟶ X)
variable (h_upper : IsPullback a f₁' f' b') (h_lower : IsPullback b' g₁ g b)
variable [LocallyQuasiFinite f₁'] [LocallyOfFiniteType f₁']
variable [LocallyQuasiFinite (f₁' ≫ g₁)] [LocallyOfFiniteType (f₁' ≫ g₁)]
variable [IsSeparated g₁] [LocallyOfFiniteType g₁]

end baseChange

section separated

variable [IsSeparated f']

end separated

end AlgebraicGeometry.Scheme.Etale

end
