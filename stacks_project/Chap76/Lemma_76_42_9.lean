/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Algebraization.Thickening
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

universe u

/- Lemma 76.42.9: in Situation 76.42.5, if 𝒦 ⊂ 𝒪_X is a quasi-coherent sheaf
of ideals, every positive-power 𝒦-thickening X_e has an equivalence
Coh_support proper over A(𝒪_{X_e}) ⥤ Coh_support proper over A(X_e, ℐ_e),
and a coherent module ℋ with support proper over A approximates (ℱ_n) by a
map α : (ℱ_n) ⟶ ℋ^∧ whose kernel and cokernel are annihilated by a power of
𝒦, then (ℱ_n) lies in the essential image of 76.42.5.1. -/

