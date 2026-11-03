/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.Convolution

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

/- Lemma 56.5.9: if `X` and `Y` are quasi-compact with affine diagonal, then the
`R`-linear exact coproduct-preserving functors
`F : Scheme.QCoh X ⥤ Scheme.QCoh Y` and `G : Scheme.QCoh Y ⥤ Scheme.QCoh Z`
have corresponding kernels `K` on `X ×_R Y` and `L` on `Y ×_R Z` by
Lemma 56.5.7, and `F ⋙ G` corresponds to the convolution kernel
`pr₁₃,*(pr₁₂^* K ⊗ pr₂₃^* L)` on `X ×_R Z`. -/

