/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Shifted.UnitShift
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (T : ℕ+ → (A ≌ A)) (S : ShiftedSpectralSequence T) (r : ℕ+)
variable {S' : ShiftedSpectralSequence T} 

/- Remark 12.20.3 (Variant) (tag `0AMI`): the shift may vary with the page. A page is a shifted
differential object for `T r`; its homology is the next page, morphisms commute with these
identifications, and the usual cycle and boundary filtrations and page quotients remain available.
-/
@[stacks 0AMI]
#check (ShiftedSpectralSequence T)

#check (S.page r : ShiftedDifferentialObject (T r).functor)
#check (S.iso r : (S.page r).homology ≅ (S.page (r + 1)).obj)

#check (HomologyPageTower.PageHomology.Functor.iso A r)

#check (ShiftedSpectralSequence.Page.cycles S r : Subobject (S.page r).obj)
#check (ShiftedSpectralSequence.Page.boundaries S r : Subobject (S.page r).obj)

#check @HomologyPageTower.PageQuotient.IsToPage
#check @HomologyPageTower.PageQuotient.toPage_isToPage
#check @HomologyPageTower.PageQuotient.IsToPage.unique

#check @HomologyPageTower.PageHomology.IsInduced
#check @HomologyPageTower.PageHomology.map_isInduced
#check @HomologyPageTower.PageHomology.IsInduced.unique

#check @HomologyPageTower.PageQuotient.IsInduced
#check @HomologyPageTower.PageQuotient.map_isInduced
#check @HomologyPageTower.PageQuotient.IsInduced.unique

section InfinityPage

variable [LocallySmall.{v} A] [WellPowered.{v} A]
  [HasWidePullbacks.{v} A] [HasCoproducts.{v} A]

end InfinityPage

section UnitShift

variable [HasShift A ℤ]
variable (U : ShiftedSpectralSequence
  (fun _ : ℕ+ ↦ (shiftFunctor A (1 : ℤ)).asEquivalence))

end UnitShift

end CategoryTheory
