/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Tor.Vanishing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence.Kunneth
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded

@[expose] public section

/-!
# The Künneth sequence over a Dedekind domain

@stack 0H80
-/

open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.Kunneth

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

end CategoryTheory.Kunneth
