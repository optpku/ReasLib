/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement

/-!
# Functorial maps of the displayed cell resolution

A map of input complexes sends each actual cell pair `(x, y)` to the corresponding pair of
images. Native free-module maps, biproduct maps and colimit maps then give all the resolution
maps. No compatible map is chosen from an existence or lifting theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w uC vC

namespace PresheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
variable {F F' K K' : Complex R} {φ : F ⟶ K} {ψ : F' ⟶ K'}

/-- A map of stages stores its actual complex map and augmentation square. -/
structure StageMap (g : K ⟶ K') (s : Stage K) (t : Stage K') where
  hom : s.complex ⟶ t.complex
  comm : hom ≫ t.augmentation = s.augmentation ≫ g

/-- The zero seed stage carries the zero map to the corresponding zero seed. -/
def seedMap (g : K ⟶ K') : StageMap g (seed K) (seed K') where
  hom := 0
  comm := by
    exact (HasZeroMorphisms.comp_zero (0 : (seed K).complex ⟶ (seed K').complex) K').trans
      (HasZeroMorphisms.zero_comp (seed K).complex g).symm

end PresheafOfModules.CellReplacement

namespace SheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {K L : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- The original map of underlying presheaf complexes. -/
def underlyingMap (f : K ⟶ L) : underlying K ⟶ underlying L :=
  ((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).map f

end SheafOfModules.CellReplacement
