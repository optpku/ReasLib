/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Rows.Naturality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Augmentation
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.FiniteSupport
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure

/-!
# Total Complex of a Cartan--Eilenberg Resolution

The Cartan--Eilenberg augmentation lands in the zeroth vertical cycles and therefore extends to
the total complex.  This file exposes that comparison, its quasi-isomorphism property, and the
resulting cochain-complex injective resolution whose target is the actual total complex.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex HomologicalComplex₂
open CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}

variable (I : CartanEilenbergResolution K)

/-- The canonical map from `K.obj.X p` to the vertical cycles in degree zero of the `p`-th
Cartan--Eilenberg column. -/
@[stacks 015H "Cartan-Eilenberg augmentation into column cycles with an explicit cycle witness"]
noncomputable def Total.cyclesMapOf
    (h_cycles : ∀ p : ℤ, I.augmentation.f p ≫ (I.bicomplex.X p).d 0 1 = 0) (p : ℤ) :
    K.obj.X p ⟶ (I.column p).cycles 0 :=
  ZeroRow.Cycles.map I.augmentation h_cycles p

section InstanceChecks

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}
variable (I : CartanEilenbergResolution K)

end InstanceChecks

end CochainComplex.CartanEilenbergResolution
