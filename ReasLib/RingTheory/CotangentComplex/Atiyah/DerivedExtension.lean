/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Atiyah.PrincipalParts
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated

/-!
# Derived scalar extension along a simplicial polynomial augmentation

The displayed cell replacement and its augmentation specify the functor, counit,
pointwise cones and cone lifts for derived degreewise scalar extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace Algebra.CotangentComplex.Atiyah

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

namespace DerivedExtensionModel

end DerivedExtensionModel

end Algebra.CotangentComplex.Atiyah
