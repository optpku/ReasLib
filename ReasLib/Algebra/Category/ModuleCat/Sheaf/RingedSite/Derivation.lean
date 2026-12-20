/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derivation.Representability
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative derivations on a ringed site

The public type is a thin sheaf-level view of mathlib's presheaf derivation owner.  It is generic
in the site; geometric namespaces only need bridge notation and specializations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- The type of `φ`-derivations from `O₂` to an `O₂`-module sheaf `F`. -/
@[stacks 04BK, stacks 01UN "topological-space specialization"]
abbrev RelativeDerivation (φ : O₁ ⟶ O₂)
    (F : SheafOfModules (RingedSite.ringSheaf J O₂)) : Type _ :=
  PresheafOfModulesOfCommRing.Derivation' F.val φ.hom

end SheafOfModules

namespace RelativeDerivation

scoped notation "Der[" φ " ; " F "]" => SheafOfModules.RelativeDerivation φ F

end RelativeDerivation

open scoped RelativeDerivation

namespace SheafOfModules.RelativeDerivation

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- Postcomposition sends a relative derivation to a derivation with a new target module sheaf. -/
def map (φ : O₁ ⟶ O₂)
    {F G : SheafOfModules (RingedSite.ringSheaf J O₂)}
    (f : F ⟶ G) : Der[φ ; F] ⟶ Der[φ ; G] :=
  PresheafOfModulesOfCommRing.Derivation'.map φ.hom f.val

end SheafOfModules.RelativeDerivation
