/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.LocalPresentation
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! # Single-sheaf derived pullback and its canonical cohomology edge map

The single-sheaf homology inverse is built from actual free generators and their relations.
The first cell stage supplies its cycle generators and the next stage kills their relations.
Native realization comparisons transport these classes to canonical derived homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

namespace SinglePullback

variable {S : Scheme.{u}} {Y X : AlgebraicSpace S}

end SinglePullback

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
