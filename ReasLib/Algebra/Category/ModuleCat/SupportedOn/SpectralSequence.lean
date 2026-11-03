/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment
public import Mathlib.CategoryTheory.Abelian.RightDerived

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

open Limits

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.SupportedOn
