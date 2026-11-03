/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.UniversalVanishing

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/- Lemma 56.5.10: if `K` is an exact Fourier--Mukai kernel on `X ×_R Y` as in
Lemma 56.5.7 (2), then for every scheme `T` over `R`, every quasicoherent
`F` on `T ×_R X`, and every `q > 0`, the higher direct image
`R^q pr₁₃,*(pr₁₂^* F ⊗ pr₂₃^* K)` on `T ×_R Y` vanishes. -/

