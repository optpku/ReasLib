/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Differentials.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials

/-!
# Stalks of relative differentials

The presheaf-level theorem that relative differentials commute with stalks combines with the
module-sheafification stalk isomorphism to identify the stalk of a relative-differentials sheaf.
Both directions are explicit composites, and the universal derivation characterizes the inverse
comparison on differentials.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.RelativeDifferentials.Stalk

variable {X : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}

/-- The morphism on stalk rings induced by a morphism of sheaves of commutative rings. -/
abbrev ringMap (φ : O₁ ⟶ O₂) (x : X) :
    O₁.presheaf.stalk x ⟶ O₂.presheaf.stalk x :=
  PresheafOfModules.RelativeDifferentials.Stalk.ringMap φ.hom x

/-- The module of Kahler differentials of the induced morphism on stalk rings. -/
noncomputable abbrev target (φ : O₁ ⟶ O₂) (x : X) :
    ModuleCat (O₂.presheaf.stalk x) :=
  PresheafOfModules.RelativeDifferentials.Stalk.target φ.hom x

end TopCat.Sheaf.RelativeDifferentials.Stalk
