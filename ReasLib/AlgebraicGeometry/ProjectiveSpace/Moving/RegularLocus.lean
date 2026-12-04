/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Moving
public import ReasLib.AlgebraicGeometry.Scheme.Variety.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle.Open

/-!
# Moving subvarieties and regular loci

This module re-exports the interfaces for moving subvarieties by linear projection
and studying regular loci of varieties. It also exposes the intersection-cycle
interface for open subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

end AlgebraicGeometry.SchemeOverField
