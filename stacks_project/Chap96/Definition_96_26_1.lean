/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.QuasiCoherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver
open CategoryTheory.ModulesOnCategory

universe u

/- Definition 96.26.1: let `p : 𝒳 ⟶ (Sch/S)_fppf` be a category fibred in
groupoids. Let `𝒪` be the sheaf of rings on `𝒳_affine`. We define the
triangulated category of quasi-coherent objects in the derived category by
the formula `QC(𝒳) = QC(𝒳_affine, 𝒪)`, where the right-hand side is
Cohomology on Sites, Definition 21.43.1. -/

/- The restricted structure sheaf `𝒪` on the chaotic affine site `𝒳_affine`. -/

/- The comparison-map category `QC(𝒳_affine, 𝒪)` of Definition 21.43.1. -/

