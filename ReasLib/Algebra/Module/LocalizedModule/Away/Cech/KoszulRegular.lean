/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Cohomology
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Koszul
public import ReasLib.RingTheory.Sequence.Koszul.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech cohomology of Koszul-regular families

A Koszul-regular finite family makes the extended alternating Cech complex
cohomologically concentrated in its top degree.

@stack 0G6L
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace LocalizedModule.Away.Cech.Alternating.Cohomology

variable {R : Type u} [CommRing R]

end LocalizedModule.Away.Cech.Alternating.Cohomology
