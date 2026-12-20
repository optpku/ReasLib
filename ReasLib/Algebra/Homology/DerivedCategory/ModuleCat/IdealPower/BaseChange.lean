/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
public import ReasLib.Algebra.Category.ModuleCat.Sequential.Restriction
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Homology.ShortComplex.IdealPower
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.Algebra.Module.IdealPower.System
public import ReasLib.CategoryTheory.Abelian.Projective.Ext.Linear

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext towers under flat base change

@stack 0EH0

This leaf owns the reusable tower data for Lemma 15.101.11.  The generic restriction
construction works for any sequential system of commutative rings equipped with compatible
maps from a fixed base ring.  The ideal-power specialization then exposes the ambient Ext
quotient tower, the reduced Ext stages, and the induced tower after restriction to the base.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem
open Opposite

noncomputable section

universe u v

namespace IadicFiniteModuleSystem.Ext.BaseChange

open CategoryTheory.SequentialInverseSystem
open CategoryTheory.Abelian

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-! ### The ideal-power base-change tower -/

/-- The extension of `I` to `B`. -/
@[stacks 0EH0 "ideal extension used in the Ext base-change tower"]
abbrev mappedIdeal (I : Ideal A) : Ideal B := Ideal.map (algebraMap A B) I

/-- The stage ring `B / (I B)^(n + 1)` in the positive-indexed base-change tower. -/
@[stacks 0EH0 "positive ideal-power base-change stage ring"]
abbrev quotientRing (I : Ideal A) (n : ℕ) : Type u :=
  (CommRingCat.IdealPower.Positive.stage
      (mappedIdeal (A := A) (B := B) I) n : Type u)

/-- The transition ring map from stage `n + 1` to stage `n`. -/
@[stacks 0EH0 "positive ideal-power base-change ring transition"]
abbrev quotientRingStep (I : Ideal A) (n : ℕ) :
    quotientRing (A := A) (B := B) I (n + 1) →+* quotientRing (A := A) (B := B) I n :=
  (CommRingCat.IdealPower.Positive.step
      (mappedIdeal (A := A) (B := B) I) n).hom

/-- The commutative-ring system of positive ideal-power stages over `B`. -/
@[stacks 0EH0 "positive ideal-power base-change ring system"]
abbrev quotientRingSystem (I : Ideal A) :
  SequentialInverseSystem CommRingCat.{u} :=
  CommRingCat.IdealPower.Positive.system
    (mappedIdeal (A := A) (B := B) I)

/-- The `A`-module tower of ambient Ext groups modulo `(I B)^(n + 1)`. -/
@[stacks 0EH0 "ambient Ext quotient tower under flat base change"]
abbrev quotientExtTower (I : Ideal A) (M N : ModuleCat.{v} B) [Small.{v} B] (i : ℕ) :
    SequentialInverseSystem (ModuleCat.{v} A) :=
  (Ideal.PowerQuotient.positiveSystem (mappedIdeal (A := A) (B := B) I)
      (ModuleCat.of B (Ext M N i))) ⋙
    ModuleCat.restrictScalars (algebraMap A B)

/-- The quotient of a `B`-module by the `(n + 1)`st extended ideal power. -/
@[stacks 0EH0 "module reduction at an ideal-power base-change stage"]
abbrev reductionModule (I : Ideal A) (M : ModuleCat.{v} B) (n : ℕ) :
    ModuleCat.{v} (quotientRing (A := A) (B := B) I n) :=
  Ideal.PowerQuotient.stageOver (mappedIdeal (A := A) (B := B) I) M (n + 1)

/-- The reduced Ext stage over `B / (I B)^(n + 1)`. -/
@[stacks 0EH0 "reduced Ext stage over an ideal-power quotient ring"]
abbrev reductionExtStage (I : Ideal A) (M N : ModuleCat.{v} B) [Small.{v} B] (i n : ℕ) :
    ModuleCat.{v} (quotientRing (A := A) (B := B) I n) :=
  ModuleCat.of (quotientRing (A := A) (B := B) I n)
    (Ext (reductionModule I M n) (reductionModule I N n) i)

/-- Evaluation of a strict reduced Ext tower at stage `n` over its quotient ring. -/
@[stacks 0EH0 "quotient-ring evaluation of a reduced Ext tower"]
abbrev reductionEvaluation (I : Ideal A) (n : ℕ) :
    ModuleSystem.{u, v} (quotientRingSystem (A := A) (B := B) I) ⥤
      ModuleCat.{v} (quotientRing (A := A) (B := B) I n) :=
  evaluation (quotientRingSystem (A := A) (B := B) I) n

/-! ### The quotient-Hom model attached to a resolution -/

namespace ResolutionModel

variable [Small.{v} B]
variable {M : ModuleCat.{v} B}
variable {F : ChainComplex (ModuleCat.{v} B) ℕ}
variable (π : F ⟶ ChainComplex.moduleSingle B M) [ChainComplex.IsFiniteFreeResolution π]

/-- The extended ideal power used at stage `n` of a resolution model. -/
@[stacks 0EH0 "ideal at a resolution-model stage"]
abbrev stageIdeal (I : Ideal A) (n : ℕ) : Ideal B :=
  mappedIdeal (A := A) (B := B) I ^ (n + 1)

namespace HomWindow

end HomWindow

end ResolutionModel

/-! ### Comparison data from a chosen resolution -/

namespace ResolutionComparison

variable [Small.{v} B]
variable {I : Ideal A} {M N : ModuleCat.{v} B} {i : ℕ}
variable {F : ChainComplex (ModuleCat.{v} B) ℕ}
variable {π : F ⟶ ChainComplex.moduleSingle B M} [ChainComplex.IsFiniteFreeResolution π]

end ResolutionComparison

end IadicFiniteModuleSystem.Ext.BaseChange

end
