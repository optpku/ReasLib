/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.BaseChange.DerivedHom.Colimit
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

/- Lemma 76.52.8: in Situation 76.52.7, the canonical cocone of derived Hom types along the
base-changed cofinal tail is a filtered colimit when `K₀` is pseudo-coherent and `L₀` has
quasi-coherent cohomology and locally finite Tor dimension as an object of
`D((X₀ ⟶ Y₀)⁻¹ 𝒪_{Y₀})`. -/

