/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatRepresentative

/-!
# Lower-bounded flat representatives

This file is the source-facing recall for Lemma 15.67.4.

@stack 0BYL
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.67.4: an object `K` of `D(R)` has Tor-amplitude in `[a, ∞]` if and only if it is
quasi-isomorphic to a K-flat cochain complex of flat `R`-modules supported in degrees `≥ a`. -/

#check @DerivedCategory.HasFlatRepresentativeGE

