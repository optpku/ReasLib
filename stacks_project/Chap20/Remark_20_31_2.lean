/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

section

variable {X : RingedSpace.{u}}

local notation "ModX" => Modules X
local notation "ModΓX" => ModuleCat (globalSectionsRing X)
local notation "DModX" => DerivedCategory ModX
local notation "DΓX" => DerivedCategory ModΓX
local notation "singleΓX" => DerivedCategory.singleFunctor ModΓX
local notation "ΓOX" => ModuleCat.of (globalSectionsRing X) (globalSectionsRing X)

/- Domain-style sampling for Remark 20.31.2:
- primary domain: the global-sections specialization of relative derived cup products on a ringed
  space, with a chosen shift-tensor identification for the coefficient class;
- sampled owner declarations:
  `CategoryTheory.Adjunction.relativeDerivedCupProduct`,
  `Adjunction.homEquiv`,
  `DerivedCategory.singleFunctor`;
- source/core/bridge triage:
  `source-facing`: the morphism obtained by cupping a class
    `ξ : Γ(X, O_X)[-i] ⟶ RΓ(X, K)` with `RΓ(X, M)`, for a chosen right-adjoint realization
    `derivedGlobalSections` of `RΓ(X,-)`;
  `core/canonical`: `CategoryTheory.Adjunction.relativeDerivedCupProduct`;
  `bridge/view`: the present specialization using the chosen isomorphism
    `RΓ(X, M)[-i] ≅ Γ(X, O_X)[-i] ⊗^L_A RΓ(X, M)`.

Primitive data here are only the representative `ξ` and the chosen shift-tensor identification.
The cup product itself is already owned by the canonical categorical declaration, so this file
should keep only a theorem-level source-facing bridge to that owner, not a second morphism-valued
API. -/

end

end AlgebraicGeometry.RingedSpace
