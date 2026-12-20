/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DifferentialOperator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential Operators on Ringed Sites

This module restricts the objectwise presheaf predicate to sheaves of modules
over a morphism of commutative ring sheaves on a fixed site.  Keeping the
definition at the underlying-presheaf boundary makes restriction,
sheafification, and sectionwise evaluation share one API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- An `O₁`-linear morphism between restrictions of `O₂`-module sheaves is a differential
operator of order at most `k` relative to `φ` when every map on sections has that order bound
over `O₁(X) → O₂(X)`. -/
@[stacks 09CR, stacks 0G3Q]
def IsDifferentialOperatorOfOrder
    (φ : O₁ ⟶ O₂) {F G : ringedSiteModuleCategory.{u, v, z, w} J O₂}
    (D : (restrictionAlong φ).obj F ⟶ (restrictionAlong φ).obj G) (k : ℕ) : Prop :=
  PresheafOfModules.IsDifferentialOperatorOfOrder φ.hom D.val k

namespace IsDifferentialOperatorOfOrder

/-- The sheaf predicate is exactly the differential-operator predicate on the
underlying module presheaves. -/
theorem iff_val
    (φ : O₁ ⟶ O₂) {F G : ringedSiteModuleCategory.{u, v, z, w} J O₂}
    (D : (restrictionAlong φ).obj F ⟶ (restrictionAlong φ).obj G) (k : ℕ) :
    IsDifferentialOperatorOfOrder φ D k ↔
      PresheafOfModules.IsDifferentialOperatorOfOrder φ.hom D.val k := Iff.rfl

/-- Evaluate a ringed-site differential operator at a section object. -/
theorem app
    (φ : O₁ ⟶ O₂) {F G : ringedSiteModuleCategory.{u, v, z, w} J O₂}
    (D : (restrictionAlong φ).obj F ⟶ (restrictionAlong φ).obj G)
    {k : ℕ} (hD : IsDifferentialOperatorOfOrder φ D k) (X : Cᵒᵖ) :
    ModuleCat.IsDifferentialOperatorOfOrder (φ.hom.app X).hom (D.val.app X) k := hD X

end IsDifferentialOperatorOfOrder

namespace DifferentialOperators

namespace sourceGroupFunctor

end sourceGroupFunctor

namespace groupFunctor

end groupFunctor

end DifferentialOperators

end SheafOfModules.RingedSite
