/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Restriction
import StacksCheckRecall

/-!
# Lemma 15.67.11

@stack 066J

Restriction of scalars along a flat ring map preserves a fixed Tor-amplitude interval.  The
shared owner uses the explicit map and its `Flat` proof, which is the reusable form of the
algebra-map specialization in this chapter.
-/

@[expose] public section

open CategoryTheory

universe u

