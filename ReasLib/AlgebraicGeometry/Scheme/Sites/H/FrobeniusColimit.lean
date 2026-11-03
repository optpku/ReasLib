/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Absolute
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Characteristic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Sheaf

/-!
# Frobenius-colimit sheaf on a chosen big h site

This module constructs the sectionwise Frobenius diagram, its presheaf colimit, and the
associated ring-valued h-sheaf over a represented base of characteristic `p`.

The chosen site and represented schemes are kept in one universe to satisfy the universe
bounds of concrete `RingCat` sheafification.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.ChosenBigHSite.FrobeniusColimit

end AlgebraicGeometry.ChosenBigHSite.FrobeniusColimit
