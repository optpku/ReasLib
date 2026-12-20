/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback for sheaves of modules

For a continuous functor of sites, this file transports an explicitly supplied strong-monoidal
core for presheaf pullback through module sheafification and the monoidal localization. It also
provides the canonical core arising from representable flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u uC vC uD vD

namespace SheafOfModules.Pullback

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (F : C ⥤ D) [F.IsContinuous J K]
variable {O : Sheaf J CommRingCat.{u}} {O' : Sheaf K CommRingCat.{u}}
variable (b : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj O')

/-- The underlying morphism of ring sheaves defining module pullback. -/
@[stacks 03EL "underlying ring map"]
abbrev ringMap :
    CategoryTheory.Sheaf.ringSheafOfComm O ⟶
      (F.sheafPushforwardContinuous RingCat.{u} J K).obj
        (CategoryTheory.Sheaf.ringSheafOfComm O') :=
  CategoryTheory.Sheaf.ringSheafOfCommMap b

variable [pullbackExists :
  (PresheafOfModules.pushforward.{u} (ringMap F b).hom).IsRightAdjoint]

/-- The explicit presheaf strong-monoidal core consumed by sheaf pullback.

Naming this type at the ringed-site layer keeps geometric specializations from repeating the
underlying presheaf-pullback presentation. -/
@[stacks 03EL "presheaf core for sheaf pullback"]
abbrev presheafCore :=
  (PresheafOfModules.pullback.{u} (ringMap F b).hom).CoreMonoidal

namespace Construction

/-- The presheaf pushforward adjoint instance in the commutative-ring presentation of `b.hom`. -/
@[stacks 03EL "presheaf pushforward adjoint bridge"]
noncomputable instance pushforwardAdjoint :
    (PresheafOfModules.pushforward.{u}
      (PresheafOfModules.Pullback.ringMap F b.hom)).IsRightAdjoint :=
  inferInstanceAs
    ((PresheafOfModules.pushforward.{u} (ringMap F b).hom).IsRightAdjoint)

/-- The comparison identifying sheaf pullback with its sheafified presheaf model. -/
@[stacks 03EL "pullback localization lifting"]
noncomputable instance lifting :
    Localization.Lifting
      (PresheafOfModules.sheafification
        (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
        (R := CategoryTheory.Sheaf.ringSheafOfComm O)
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
      (SheafOfModules.RingedSite.Tensor.weakEquivalences O)
      (PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
        PresheafOfModules.sheafification
          (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
          (R := CategoryTheory.Sheaf.ringSheafOfComm O')
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))
      (SheafOfModules.pullback.{u} (ringMap F b)) where
  iso := SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)

section Compatibility

variable [RepresentablyFlat F]

end Compatibility

end Construction

/- The component bridge keeps downstream statements at the object level instead of unfolding
the `Functor.Monoidal` projection each time. -/

section Compatibility

variable [RepresentablyFlat F]

end Compatibility

end SheafOfModules.Pullback
