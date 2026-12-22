/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PresheafMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheafification of pointwise tensor products

This file owns the concrete object obtained by tensoring two module presheaves pointwise and then
sheafifying.  It is independent of the monoidal-localization construction on module sheaves and
therefore serves as its bootstrap presentation as well as a reusable target for presheaf-level
bilinear constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.ModuleSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The bifunctor which tensors two module presheaves pointwise and then sheafifies. -/
@[stacks 03L6 "sheafified pointwise tensor bifunctor"]
noncomputable def tensorFunctor :
    PresheafOfModules (Sheaf.ringSheafOfComm O).obj ⥤
      PresheafOfModules (Sheaf.ringSheafOfComm O).obj ⥤ ringedSiteModuleCategory J O :=
  (Functor.postcompose₂.obj (moduleSheafification O)).obj
    (MonoidalCategory.curriedTensor _)

/-- Sheafification of the pointwise tensor product of two module presheaves. -/
@[stacks 03L6 "sheafification of a pointwise module-presheaf tensor product"]
noncomputable abbrev tensorObj
    (P Q : PresheafOfModules (Sheaf.ringSheafOfComm O).obj) : ringedSiteModuleCategory J O :=
  ((tensorFunctor O).obj P).obj Q

/-- The morphism between sheafified pointwise tensor products induced in the two factors. -/
@[stacks 03L6 "maps between sheafified pointwise tensor products"]
noncomputable def tensorMap
    {P₁ P₂ Q₁ Q₂ : PresheafOfModules (Sheaf.ringSheafOfComm O).obj}
    (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) :
    tensorObj O P₁ Q₁ ⟶ tensorObj O P₂ Q₂ :=
  ((tensorFunctor O).map f).app Q₁ ≫ ((tensorFunctor O).obj P₂).map g

/-- The sheafification unit from a pointwise tensor presheaf to the underlying presheaf of its
sheafification. -/
@[stacks 03L6 "unit for a sheafified pointwise tensor product"]
noncomputable def tensorUnitToVal
    (P Q : PresheafOfModules (Sheaf.ringSheafOfComm O).obj) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O.obj) P Q ⟶ (tensorObj O P Q).val :=
  moduleSheafificationUnitToVal O _

/-- The sheafification adjunction identifies maps out of a sheafified pointwise tensor with maps
from the pointwise tensor presheaf. -/
@[stacks 03L6 "Hom equivalence for a sheafified tensor product"]
noncomputable def tensorHomEquiv
    {P Q : PresheafOfModules (Sheaf.ringSheafOfComm O).obj}
    (H : ringedSiteModuleCategory J O) :
    (tensorObj O P Q ⟶ H) ≃
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O.obj) P Q ⟶ H.val) :=
  moduleSheafificationHomEquiv O _ H

/-- Descend an explicitly supplied morphism from a pointwise tensor presheaf to a module sheaf. -/
@[stacks 03L6 "descent from a pointwise tensor presheaf"]
noncomputable def tensorLift
    {P Q : PresheafOfModules (Sheaf.ringSheafOfComm O).obj}
    (H : ringedSiteModuleCategory J O)
    (f : PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O.obj) P Q ⟶ H.val) :
    tensorObj O P Q ⟶ H :=
  (tensorHomEquiv O H).symm f

end SheafOfModules.RingedSite.ModuleSheafification
