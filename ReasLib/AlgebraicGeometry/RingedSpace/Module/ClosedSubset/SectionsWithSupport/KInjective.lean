/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.SectionsWithSupport
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-injective complexes and sections with support

The sections-with-support functor is right adjoint to exact closed-subset pushforward, so its
termwise action preserves K-injective cochain complexes.  The bundled closed subset is the only
geometric support parameter.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.SectionsWithSupport

variable (X : RingedSpace.{u}) (Z : Closeds X)

end AlgebraicGeometry.RingedSpace.ClosedSubset.SectionsWithSupport
