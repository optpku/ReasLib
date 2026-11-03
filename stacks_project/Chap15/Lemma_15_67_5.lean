/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Triangulated

@[expose] public section

/-!
# Lemma 15.67.5

@stack 0655
-/

open CategoryTheory
open CategoryTheory.Pretriangulated

universe u

/- Lemma 15.67.5 (1): Tor-amplitude propagates to the third vertex of a distinguished
triangle. -/
/- Lemma 15.67.5 (2): Tor-amplitude propagates to the middle vertex of a distinguished
triangle. -/
/- Lemma 15.67.5 (3): Tor-amplitude propagates to the first vertex of a distinguished
triangle. -/
/- Shifts translate Tor-amplitude intervals and preserve finite Tor dimension. -/
