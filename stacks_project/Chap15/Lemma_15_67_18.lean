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
# Lemma 15.67.18

@stack 0DJF

The relative faithfully-flat Tor-amplitude equivalence is owned by the scalar-extension leaf.
-/

open CategoryTheory

universe u

/- Lemma 15.67.18: faithfully flat base change preserves Tor-amplitude measured over `R`. -/

