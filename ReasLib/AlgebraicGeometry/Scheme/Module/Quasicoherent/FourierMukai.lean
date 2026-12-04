/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Linearity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward

/-!
# Scheme-module operations for Fourier–Mukai transforms

This module gathers the ingredients for the pullback–tensor–pushforward
construction of integral transforms. It re-exports scheme fiber products,
the tensor product of module sheaves, and the quasi-coherent module API for
pullback, pushforward, and linear functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.QCoh

namespace fourierMukaiFunctor

end fourierMukaiFunctor

end AlgebraicGeometry.Scheme.QCoh
