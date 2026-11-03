/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.LinearMap.CoefficientIdeal
import StacksCheckRecall

@[expose] public section

universe u v w x

/- Lemma 38.23.2: a surjective linear map from a projective module admits an ideal whose
image in every scalar extension vanishes exactly when the base-changed map is bijective. -/

