/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Homology

/-!
# Lemma 15.67.9

@stack 066I

The source is stated for rings.  This recall records the current commutative-ring specialization
used by the ModuleCat derived tensor API.  The owner exposes both the literal intervals
`[a - i, b - i]` on `Hⁱ(K)[0]` and the equivalent common interval `[a, b]` on
`ShiftedCohomology.family`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 15.67.9 (066I) (1): bounded Tor-amplitude from the source-indexed cohomology
intervals. -/
/- Lemma 15.67.9 (066I) (2): bounded cohomology of finite Tor dimension. -/
/- Shift, finite-support induction, and lower-truncation ingredients exposed by the owners. -/
