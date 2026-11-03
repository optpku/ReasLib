/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.Limit

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 57.15.4: if `S` is a directed inverse limit of qcqs schemes with affine
transition morphisms, `X0` and `Y0` are smooth proper over a distinguished stage
`S0`, and `K` is the Fourier--Mukai kernel of a relative equivalence from the
base-changed pair over `S`, then some later stage `Si` admits a Fourier--Mukai
kernel of a relative equivalence from `Xi` to `Yi` over `Si`. -/

