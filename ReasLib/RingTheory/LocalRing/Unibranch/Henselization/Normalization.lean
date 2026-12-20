/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.LocalRing.Unibranch
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalization after Henselization

For a local ring `A` and a Henselization `Ah`, this leaf records the maximal- and minimal-prime
geometry of `Unibranch.normalization A ⊗[A] Ah`.

@stack 0C24
-/

@[expose] public section

open Ideal
open scoped TensorProduct

universe u v

noncomputable section

namespace Unibranch.Henselization

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

/-- The base change of the normalization of `A_red` to a Henselization of `A`. -/
@[stacks 0C24 "normalization base change"]
abbrev normalizationBaseChange := Unibranch.normalization A ⊗[A] Ah

/-- The canonical ring map from the normalization into its Henselization base change. -/
@[stacks 0C24 "left normalization map"]
abbrev normalizationMap :
    Unibranch.normalization A →+* normalizationBaseChange (A := A) (Ah := Ah) :=
  Algebra.TensorProduct.includeLeftRingHom

/-- The canonical ring map from the Henselization into the normalization base change. -/
@[stacks 0C24 "right Henselization map"]
abbrev henselizationMap : Ah →+* normalizationBaseChange (A := A) (Ah := Ah) :=
  (Algebra.TensorProduct.includeRight :
    Ah →ₐ[A] normalizationBaseChange (A := A) (Ah := Ah)).toRingHom

end Unibranch.Henselization
