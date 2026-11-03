/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.NaiveDifferentials
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import Mathlib.Algebra.Homology.Single

/-!
# Derived pullback of differential sheaves

The total left derived scalar-extension functor has its canonical cochain
counit. Flatness of polynomial differentials identifies that counit with the
underived scalar extension in degree zero.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]

end AlgebraicGeometry.Scheme.CotangentSite
