/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.67.17

@stack 068S

The faithfully-flat Tor-amplitude reflection is owned by the explicit ring-hom API in
`ScalarExtension.TorAmplitude`.
-/

open CategoryTheory

universe u

/- Lemma 15.67.17: faithfully flat base change reflects Tor-amplitude in `[a, b]`. -/

