/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Extension
import StacksCheckRecall

/-!
# Lemma 31.28.3

Extension of invertible modules across a UFD complement.

@stack 0BD9
-/

@[expose] public section

universe u

/- Lemma 31.28.3: let `X` be a locally Noetherian scheme, let `U ⊆ X` be an open subscheme,
and let `ℒ` be an invertible module on `U`. If every stalk `𝒪_{X,x}` at a point of `X \ U`
is a unique factorization domain, then `ℒ` extends to an invertible module on `X`. -/

