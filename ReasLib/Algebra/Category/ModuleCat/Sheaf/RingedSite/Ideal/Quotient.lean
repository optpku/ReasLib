/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients by ideal sheaves on a ringed site

The quotient of a ring sheaf by an ideal sheaf is obtained by sheafifying the presheaf of
sectionwise quotients.  The section objects, restriction maps, projections, and change-of-rings
maps are explicit data; functoriality and naturality are isolated as named proof obligations.
Quotients by ideal powers carry maps for every inequality of exponents, hence canonical inverse
systems of presheaves and sheaves, whose successive kernels own the associated graded pieces.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O O' : Sheaf J CommRingCat.{w}}

namespace IdealPower

/-- Some uniform power of the ideal sheaf `I` annihilates every section of `F`. -/
@[stacks 0GLY "annihilation condition"]
def IsAnnihilated
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory J O) : Prop :=
  ∃ n : ℕ, ∀ U : Cᵒᵖ,
    letI : Module (O.obj.obj U) (F.val.obj U) := (F.val.obj U).isModule
    IdealSheaf.sections I U ^ n ≤
      Module.annihilator (O.obj.obj U) (F.val.obj U)

end IdealPower

namespace IdealSheaf.Quotient

/-- The section object of the quotient presheaf `O / I`. -/
noncomputable abbrev sections
    (I : Subobject (unitModule J O)) (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (O.obj.obj U ⧸ IdealSheaf.sections I U)

/-- The quotient projection on one object of the site. -/
noncomputable def sectionProjection
    (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    O.obj.obj U ⟶ sections I U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

section QuotientSheaf

variable [HasWeakSheafify J CommRingCat.{w}]

end QuotientSheaf

end IdealSheaf.Quotient

namespace IdealSheaf.PowerQuotient

/-- The section object of the quotient presheaf `O / I ^ n`. -/
noncomputable abbrev sections
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (O.obj.obj U ⧸ IdealSheaf.sections I U ^ n)

/-- The quotient-by-`I ^ n` projection on one object of the site. -/
noncomputable def sectionProjection
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) :
    O.obj.obj U ⟶ sections I n U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

section Sheafification

variable [HasWeakSheafify J CommRingCat.{w}]

end Sheafification

/-- The canonical section map `O(U) / I(U) ^ m ⟶ O(U) / I(U) ^ n` associated to an
inequality `n ≤ m`. -/
noncomputable def sectionMap
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) (U : Cᵒᵖ) :
    sections I m U ⟶ sections I n U :=
  CommRingCat.ofHom (Ideal.Quotient.factorPow (IdealSheaf.sections I U) h)

/-- The one-step section map `O(U) / I(U) ^ (n + 1) ⟶ O(U) / I(U) ^ n`. -/
noncomputable abbrev sectionTransition
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) :
    sections I (n + 1) U ⟶ sections I n U :=
  sectionMap I n.le_succ U

section Sheaf

variable [HasWeakSheafify J CommRingCat.{w}]

end Sheaf

end IdealSheaf.PowerQuotient

namespace IdealSheaf.TargetQuotient

/-- The image of `I(U)` in the target section ring under a map `O ⟶ O'`. -/
noncomputable def ideal
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    Ideal (O'.obj.obj U) :=
  Ideal.map (alpha.hom.app U).hom (IdealSheaf.sections I U)

/-- The section object of `O' / I O'`. -/
noncomputable abbrev sections
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    CommRingCat.{w} :=
  CommRingCat.of (O'.obj.obj U ⧸ ideal alpha I U)

/-- The quotient projection onto a target quotient section. -/
noncomputable def sectionProjection
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    O'.obj.obj U ⟶ sections alpha I U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

section TargetQuotientSheaf

variable [HasWeakSheafify J CommRingCat.{w}]

end TargetQuotientSheaf

/-- The map from a source quotient section to the corresponding target quotient section. -/
noncomputable def sectionMap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    IdealSheaf.Quotient.sections I U ⟶ sections alpha I U :=
  CommRingCat.ofHom <|
    Ideal.quotientMap (ideal alpha I U) (alpha.hom.app U).hom
      Ideal.le_comap_map

section QuotientSheafMap

variable [HasWeakSheafify J CommRingCat.{w}]

end QuotientSheafMap

end IdealSheaf.TargetQuotient

end SheafOfModules.RingedSite
