/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FourierMukai.Adjunction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

/- Lemma 57.8.9 (1): if `S` is Noetherian and `X`, `Y` are proper and flat over `S`,
a perfect kernel on `X ×_S Y` induces a Fourier--Mukai functor
`Φ_K : D_perf(𝒪_X) ⟶ D_perf(𝒪_Y)`. -/

/- Lemma 57.8.9 (2): composition of perfect Fourier--Mukai transforms is naturally
isomorphic to the transform of the perfect convolution kernel. -/

/- Lemma 57.8.9 (3): the pr₁ dualizing kernel gives the specified right adjoint
when the source morphism is Gorenstein. -/

/- Lemma 57.8.9 (4): the pr₂ dualizing kernel gives the specified left adjoint
when the target morphism is Gorenstein. -/

end AlgebraicGeometry.Scheme.FourierMukai
