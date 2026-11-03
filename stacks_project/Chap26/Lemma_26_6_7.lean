/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineScheme.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/- Lemma 26.6.7: affine schemes have finite limits, these limits are computed
in locally ringed spaces, and affine pullbacks are spectra of tensor
products. -/
@[stacks 01I4] #check (inferInstance : HasFiniteLimits AffineScheme)

@[stacks 01I4 "products of affine spectra"] #check prodSpecIso

@[stacks 01I4 "fiber products of affine spectra"] #check pullbackSpecIso
#check pullbackSpecIso_inv_fst
#check pullbackSpecIso_inv_snd
