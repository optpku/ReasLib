/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.PrincipalOpen.KoszulDetection

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open KoszulComplex.PowerTower
open PrincipalOpenCech

/- Lemma 36.40.2 (1): vanishing of `Ext⁽n⁾(K, E.obj)` for every `n ≤ a`, where
`K` is the affine stage-zero Koszul object associated to `f`, makes the upper truncation
at `a` of the canonical map `E.obj ⟶ Rj_*(E.obj|_U)` an isomorphism. -/

/- Lemma 36.40.2 (2): if the upper truncation at `a` of the canonical map
`E.obj ⟶ Rj_*(E.obj|_U)` is an isomorphism, then `Ext⁽n⁾(K, E.obj)` vanishes for every
`n ≤ a - 1`, where `K` is the affine stage-zero Koszul object associated to `f`. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
