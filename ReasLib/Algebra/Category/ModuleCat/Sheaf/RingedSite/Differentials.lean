/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative differentials on a ringed site

This file owns the sheafification of the canonical presheaf of relative differentials.  The
construction is site-generic; topological-space and ringed-space APIs should be specializations
of this owner.
-/

@[expose] public section

open CategoryTheory
open PresheafOfModulesOfCommRing.DifferentialsConstruction
open scoped RelativeDerivation

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- The sheaf of relative differentials of `O₂` over `O₁`, obtained by sheafifying the
canonical presheaf of Kähler differentials. -/
@[stacks 04BN, stacks 08RP "topological-space specialization"]
abbrev relativeDifferentials (φ : O₁ ⟶ O₂) :
    SheafOfModules (Sheaf.ringSheafOfComm O₂) :=
  (PresheafOfModules.sheafification
    (𝟙 (Sheaf.ringSheafOfComm O₂).obj)).obj (relativeDifferentials' φ.hom)

@[inherit_doc relativeDifferentials]
scoped[SheafOfModules.RingedSite] notation:max "Ω(" φ ")" =>
  SheafOfModules.RingedSite.relativeDifferentials φ

open scoped SheafOfModules.RingedSite

/-- The universal derivation `O₂ ⟶ Ω(φ)`. -/
@[stacks 08RP "universal derivation"]
def relativeDifferential (φ : O₁ ⟶ O₂) :
    Der[φ ; Ω(φ)] :=
  (derivation' φ.hom).postcomp
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Sheaf.ringSheafOfComm O₂).obj)).unit.app
      (relativeDifferentials' φ.hom))

/-- The morphism from `Ω(φ)` induced by a target `φ`-derivation. -/
def relativeDifferentialDesc (φ : O₁ ⟶ O₂)
    {F : SheafOfModules (Sheaf.ringSheafOfComm O₂)} (D : Der[φ ; F]) :
    Ω(φ) ⟶ F :=
  (PresheafOfModules.sheafificationHomEquiv
    (𝟙 (Sheaf.ringSheafOfComm O₂).obj)).symm ((isUniversal' φ.hom).desc D)

namespace RelativeDifferentials

end RelativeDifferentials

end SheafOfModules.RingedSite
