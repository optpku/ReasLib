/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

@[expose] public section

/-!
# Triangulated derived pullback on ringed spaces

The generic exactness API for total left derived functors equips derived module pullback
with its canonical shift comparison and triangulated structure.
-/

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived

end AlgebraicGeometry.RingedSpace.modulePullbackDerived
