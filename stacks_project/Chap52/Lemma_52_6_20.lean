/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Completion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf.CommAlg
open FilteredComplex.Cohomology.Convergence
open FilteredComplex.RightDerived.SpectralSequence
open SheafOfModules.CommAlg
open RingedSite.Hom.ModuleDerived
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf
open DerivedCategory

noncomputable section

universe u

variable {A : Type u} {C : Type u}
variable [CommRing A] [SmallCategory C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{u} A) CommRingCat.{u})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J (CommAlgCat.{u} A)}

/- Lemma 52.6.20: derived completion commutes with base-valued derived global sections for
an ordinary module sheaf and a finitely generated ideal. -/

variable (I : Ideal A) (hI : I.FG) (F₀ : Modules.{u} O)
variable {Fhat : DerivedCategory (Modules.{u} O)}

/- Every finitely generated base ideal admits derived-completion reflector data. -/

/- The universal completion lift factors the morphism defining the comparison. -/

/- The first spectral sequence has second page given by the cohomology of completed
cohomology modules and converges to completed derived global sections. -/

/- The completed sheaf has a convergent hypercohomology spectral sequence. -/

/- The second page consists of right-derived global sections of the cohomology sheaves. -/

/- The first second page consists of cohomology of completed cohomology modules. -/

/- Both spectral sequences retain their convergence specifications. -/

/- Both abutments compare to cohomology of the same supplied derived completion. -/

