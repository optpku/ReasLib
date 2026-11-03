/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ComplexSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Hypercohomology.Pullback
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-! Source-facing checks for the derived étale hypercohomology API. -/

#check @CategoryTheory.Functor.sheafAdjunctionContinuous
#check @CategoryTheory.sheafSectionsNatIsoEvaluation
#check @CategoryTheory.Functor.RightDerived.Cochain.unit

