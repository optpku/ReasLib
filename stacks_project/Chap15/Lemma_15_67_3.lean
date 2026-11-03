/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatRepresentative

/-!
# Flat representatives in a finite Tor-amplitude interval

This file is the source-facing recall for Lemma 15.67.3.

@stack 0654
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.67.3: an object `K` of `D(R)` has Tor-amplitude in `[a, b]` if and only if it is
quasi-isomorphic to a complex of flat `R`-modules supported in `[a, b]`. -/

#check @DerivedCategory.HasFlatRepresentativeIn

