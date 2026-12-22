/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Restriction of module-sheaf sections on ringed sites

This leaf exposes the ordinary restriction maps on sections of a module sheaf over a ringed
site, together with their basic functoriality.  It is independent of topology-specific covering
or finiteness hypotheses.
-/

@[expose] public section

open CategoryTheory
open Opposite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

/-- Restrict a section of a module sheaf along a morphism in the underlying site. -/
def sectionRestriction {U V : C} (f : V ⟶ U) (ℱ : ringedSiteModuleCategory J 𝒪) :
    (SheafOfModules.evaluation (Sheaf.ringSheafOfComm 𝒪) (op U)).obj ℱ →
      (SheafOfModules.evaluation (Sheaf.ringSheafOfComm 𝒪) (op V)).obj ℱ :=
  ((SheafOfModules.toSheaf (Sheaf.ringSheafOfComm 𝒪)).obj ℱ).1.map f.op

end SheafOfModules.RingedSite
