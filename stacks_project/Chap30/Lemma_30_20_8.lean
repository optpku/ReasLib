/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.CoherentVanishing
import StacksCheckRecall

/-!
# Vanishing of higher direct images on finite fibres

For a proper morphism to a locally Noetherian scheme, the stalks of
positive higher direct images of a coherent module vanish at any point
with finite fibre.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 30.20.8: let `f : X ⟶ Y` be a morphism of schemes and let `y` be a
point of `Y`. Assume `Y` is locally Noetherian, `f` is proper, and the fibre
`f ⁻¹' {y}` is finite. Then for any coherent `𝒪_X`-module `F` and every
`p > 0`, the stalk of `R^p f_* F` at `y` vanishes. -/

end AlgebraicGeometry.Scheme
