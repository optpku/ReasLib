/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.InjectiveHomotopy
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
import StacksCheckRecall

@[expose] public section

open CategoryTheory HomologicalComplex
open FilteredObject.Finite.CochainComplex
open scoped FilteredObject.Finite

universe v u

/- Exercise 111.30.13: in an abelian category `𝒜`, if `K` and `L` are bounded-below
complexes in `Filᶠ(𝒜)` and `I` is a bounded-below complex of filtered injective objects,
and if `α : K.obj ⟶ L.obj` is a filtered quasi-isomorphism, then any two cochain maps
`β₁, β₂ : L.obj ⟶ I` making the solid triangle with `γ : K.obj ⟶ I` commute up to
homotopy are themselves homotopic. -/

