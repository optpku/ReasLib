/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor
public import stacks_project.Chap82.Definition_82_18_1_ChernCap
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Topology.LocallyFinsupp
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.LocallyFiniteSum
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import stacks_project.Chap65.Definition_65_13_2_Separation
public import stacks_project.Chap66.Definition_66_29_1_RingedSite
public import stacks_project.Chap67.Definition_67_4_2_Separation
public import stacks_project.Chap67.Definition_67_33_2_RelativeDimension
public import stacks_project.Chap67.Definition_67_40_1_Proper
public import stacks_project.Chap67.Lemma_67_4_9
public import stacks_project.Chap67.Lemma_67_30_5_Flat
public import stacks_project.Chap68.Lemma_68_12_8_Decent
public import stacks_project.Chap70.Lemma_70_5_4_PointClosure
public import stacks_project.Chap71.Definition_71_7_6_ZeroScheme
public import stacks_project.Chap71.Lemma_71_6_12_Pullback
public import stacks_project.Chap72.Definition_72_5_2_ResidueField
public import stacks_project.Chap76.Lemma_76_32_2
public import stacks_project.Chap82.Definition_82_15_1_Chow
public import stacks_project.Chap82.Lemma_82_4_3_Length

/-!
# Chow cohomology of good algebraic spaces

In Situation 82.2.1, the Chow cohomology of a good algebraic space `X / B` is
the graded `ℤ`-algebra `A^*(X)` whose degree-`p` component is the group
`A^p(X ⟶ X)` of bivariant classes of `𝟙 X` acting on Chow groups.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open Function Set Topology
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

end ClosedSubspace

namespace Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 

namespace GysinConstruction

variable {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]

-- Local instance justification (proof-local temporary data): The generator formula uses the reduced point closure over the fixed good base; install its two proved finiteness properties only in this construction.

end GysinConstruction

end Hom

namespace ChowCohomology

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

end ChowCohomology

end AlgebraicGeometry.AlgebraicSpace
