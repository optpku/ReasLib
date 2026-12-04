/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Supported modules and spectral sequences

This module re-exports the category of modules supported on a subset of the
prime spectrum, together with right-derived functor machinery for abelian
categories and bounded-below derived categories. It also re-exports finite
abutment for cohomological spectral sequences, which relates their stabilized
terms to the graded pieces of a finite filtration on the target.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

open Limits

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.SupportedOn
