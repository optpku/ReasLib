/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.Lifted
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-!
# The canonical comparison for derived quasi-coherent objects on an algebraic stack

Module sheafification on the chaotic affine site is followed by extension from
the affine basis and sheafification on the fppf site. The exact derived functor
lands in locally quasi-coherent flat-base-change cohomology and then in the
Verdier quotient by parasitic cohomology.
-/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits RingedSite RingedSite.Hom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}} (X : GroupoidsOver S) 

end AlgebraicGeometry.AlgebraicStack
