/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearProjection.Intersection
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regular
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle.Variety
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle

/-!
# Moving subvarieties by linear projection
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

end AlgebraicGeometry.SchemeOverField
