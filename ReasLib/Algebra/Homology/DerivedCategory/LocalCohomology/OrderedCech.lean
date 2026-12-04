/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Ordered
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Ordered Čech terms for local cohomology

This module re-exports the ordered Čech terms for a finite family of ring elements.
In each degree, the term is a product of coefficient-module localizations at the
products indexed by increasing tuples. The augmentation maps the coefficient
module into the product of its localizations at the individual elements.
The module also exposes the derived category of modules and the construction
that extends a complex along an embedding of complex shapes.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology.OrderedCech

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology.OrderedCech
