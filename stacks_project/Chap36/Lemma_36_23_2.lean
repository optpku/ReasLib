/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.RelativeFlat
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open CategoryTheory.MonoidalCategory
open RingedSpace.ModuleDerived
open DerivedCategory.DerivedTensor.Bifunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeFlatComplex

variable {X S : Scheme.{u}} (a : X ⟶ S)
variable [h_quasiCompact : AlgebraicGeometry.QuasiCompact a]
variable [h_quasiSeparated : AlgebraicGeometry.QuasiSeparated a]
variable (F : ℤ → Scheme.QCoh X)
variable (K : CochainComplex (ModuleCech.relativeSpace a.toShHom).Modules ℤ)
variable (termIso : ∀ n, K.X n ≅ SheafOfModules.relativeModule (F n).obj a.toShHom)

variable (hBoundedAbove : RingedSpace.CochainComplex.IsLocallyBoundedAbove K)
variable (hBoundedBelow : RingedSpace.CochainComplex.IsLocallyBoundedBelow K)

/- Lemma 36.23.2 (1): the derived pushforward of a locally bounded coefficient-linear
complex with relatively flat quasicoherent terms is locally bounded. -/

/- Lemma 36.23.2 (2): the derived pushforward has quasicoherent cohomology. -/

section LocalTor

/- Lemma 36.23.2 (3): the derived pushforward locally has finite Tor dimension. -/

end LocalTor

section ProjectionFormula

/- Lemma 36.23.2 (4): for a quasicoherent module, the canonical module projection-formula
map to the derived pushforward of the ordinary tensor complex is invertible. -/

/- Lemma 36.23.2 (5): the canonical derived projection-formula map is invertible for every
complex with quasicoherent cohomology on the base. -/

end ProjectionFormula

end AlgebraicGeometry.Scheme.RelativeFlatComplex
