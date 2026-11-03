/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.CommAlgCat.Over.Target.Localization
public import ReasLib.RingTheory.Localization.AtPrime.SeparableClosure

@[expose] public section

/-!
# Separable closures of localized target residue maps

This leaf connects the target-kernel localization API with the map-oriented
separable-closure API.  It is independent of strict henselizations and
pointed-etale presentations.

@stack 04GW
-/

universe u v

namespace CommAlgCat.Over.Target.Localization

variable {R : Type u} [CommRing R]
variable {p : Ideal R} [p.IsPrime]
variable {K : Type v} [Field K] [Algebra R K]

end CommAlgCat.Over.Target.Localization
