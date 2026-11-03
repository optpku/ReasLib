/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RationalEquivalence
public import ReasLib.Topology.LocallyFinite.Refinement

/-!
# Rational equivalence of locally finite sums on algebraic spaces

Boundary presentations contained in a locally finite family of closed subsets
combine into a locally finite presentation for the difference of cycle sums.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set Topology TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 

end Hom

end AlgebraicGeometry.AlgebraicSpace
