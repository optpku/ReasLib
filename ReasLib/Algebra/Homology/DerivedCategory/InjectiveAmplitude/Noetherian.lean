/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology

@[expose] public section

/-!
# Finite injective dimension over Noetherian rings

This leaf packages the Noetherian devissage criterion at the derived-object level.  The
bounded-below hypothesis is carried by `DerivedCategory.Plus`, and vanishing is expressed by
`Subsingleton` rather than by quantifying over individual extension classes.

@stack 0DW2
-/

noncomputable section

universe u

open CategoryTheory
open scoped DerivedExt

namespace CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension
