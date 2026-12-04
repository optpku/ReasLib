/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.QcqsAffine
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.RelativeEquivalence

/-!
# Imports for Fourier–Mukai kernels over inverse limits

This module brings together relative Fourier–Mukai theory and inverse systems of
quasi-compact, quasi-separated schemes with affine transition morphisms. The
limit API packages a specified limit cone together with a distinguished stage.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

