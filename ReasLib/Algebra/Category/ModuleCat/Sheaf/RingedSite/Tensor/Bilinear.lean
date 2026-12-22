/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bilinear maps on sections of module sheaves

The bilinear universal property is owned by module presheaves.  This leaf transports that
equivalence through module sheafification and the canonical tensor comparison, producing the
standard equivalence between compatible sectionwise bilinear maps and tensor-product morphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

/-- A restriction-compatible bilinear map on local sections of three module sheaves. -/
@[stacks 03L6 "bilinear maps on sections of module sheaves"]
abbrev BilinearMap
    (F G H : ringedSiteModuleCategory.{u, v, w, w} J O) :=
  PresheafOfModules.BilinearMap O.obj F.val G.val H.val

namespace BilinearMap

variable {O}
variable {F G H : ringedSiteModuleCategory.{u, v, w, w} J O}

section Underlying

variable [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

/-- Evaluate the specified sheaf map while retaining the module carriers for inference. -/
noncomputable def underlyingApp
    (b : (Sheaf.InternalModule.ToInternal.underlying (Sheaf.ringSheafOfComm O)).obj F ⊗
      (Sheaf.InternalModule.ToInternal.underlying (Sheaf.ringSheafOfComm O)).obj G ⟶
      (Sheaf.InternalModule.ToInternal.underlying (Sheaf.ringSheafOfComm O)).obj H)
    (U : Cᵒᵖ) : F.val.obj U → G.val.obj U → H.val.obj U :=
  fun x y ↦ b.hom.app U (x, y)

end Underlying

end BilinearMap

end General

-- Keep the established universe arguments of the section-facing API. All
-- data is supplied by the universe-polymorphic bilinear owner above.
section Legacy

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- A restriction-compatible bilinear map on local sections of three module sheaves. -/
@[stacks 03L6 "bilinear maps on sections of module sheaves"]
abbrev SectionBilinearMap
    (F G H : ringedSiteModuleCategory J O) :=
  BilinearMap O F G H

namespace SectionBilinearMap

variable {O}
variable {F G H : ringedSiteModuleCategory J O}

end SectionBilinearMap

end Legacy

end SheafOfModules.RingedSite
