/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal restriction to a localized ringed site

Restriction of module sheaves to the slice over an object preserves the tensor unit and tensor
products.  On presheaves, its strong-monoidal structure is transported from plain precomposition
along the explicit identity-restriction isomorphism.  The sheaf-level structure is then descended
through module sheafification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{w}) (U : C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

namespace Construction

/-- The pointwise monoidal structure on module presheaves over the restricted commutative-ring
presheaf.  This bridges the direct precomposition presentation of the underlying ring presheaf. -/
@[stacks 0FRV "slice presheaf monoidal presentation", implicit_reducible]
noncomputable def precompMonoidalCategory :
    MonoidalCategory
      (PresheafOfModules.{w} ((Over.forget U).op ⋙ (Sheaf.ringSheafOfComm O).obj)) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := (Over.forget U).op ⋙ O.obj)

/-- Plain precomposition to `C / U`, presented over the underlying ring presheaf of `O`, has
Mathlib's canonical strong-monoidal structure. -/
@[stacks 0FRV "strong-monoidal plain presheaf restriction", implicit_reducible]
noncomputable def precompositionMonoidal :
    @Functor.Monoidal
      (PresheafOfModules.{w} (Sheaf.ringSheafOfComm O).obj) _
      (PresheafOfModulesOfCommRing.monoidalCategory (R := O.obj))
      (PresheafOfModules.{w} ((Over.forget U).op ⋙ (Sheaf.ringSheafOfComm O).obj)) _
      (precompMonoidalCategory O U)
      (PresheafOfModules.pushforward₀
        (Over.forget U) (Sheaf.ringSheafOfComm O).obj) :=
  (inferInstance :
    (PresheafOfModules.pushforward₀OfCommRingCat.{w} (Over.forget U) O.obj).Monoidal)

section Sheafification

variable [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]

end Sheafification

end Construction

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]

end SheafOfModules.RingedSite.Localization

end
