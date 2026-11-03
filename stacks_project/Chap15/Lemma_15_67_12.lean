/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Restriction
import StacksCheckRecall

/-!
# Lemma 15.67.12

@stack 066K

The reusable theorem is stated for an explicit ring homomorphism and its canonical target module.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.67.12: restriction across a map of Tor dimension at most `d` lowers the
Tor-amplitude bound by `d`. -/

