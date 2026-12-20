/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.ProjectionHomotopy
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateSubobject
public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage
public import ReasLib.Algebra.Homology.Homotopy.Contractible
public import ReasLib.Algebra.Homology.Homotopy.Whisker

/-!
# Contractibility of the Dold--Kan degenerate complex

The complement-projector homotopy restricts to an explicit contraction of the degenerate
subcomplex. The construction only uses the limits and colimits needed to form that subcomplex;
it does not require an abelian category.

@stack 019C
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryCoproducts C] [HasImages C]

namespace degenerateComplex

namespace contraction

end contraction

end degenerateComplex

end AlgebraicTopology.DoldKan

namespace AlgebraicTopology.DoldKan.QInfty

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [HasImages (ChainComplex C ℕ)] [HasStrongEpiImages (ChainComplex C ℕ)]

namespace contraction

/-- The complement-projector null-homotopy restricted to the canonical image of `QInfty`. -/
@[stacks 019C "canonical QInfty image projector homotopy"]
noncomputable def projector (U : SimplicialObject C) :
    Homotopy
      ((QInfty.fromImage U ≫ (QInfty : K[U] ⟶ K[U])) ≫ QInfty.toImage U)
      ((QInfty.fromImage U ≫ (0 : K[U] ⟶ K[U])) ≫ QInfty.toImage U) :=
  Homotopy.whisker (QInfty.fromImage U) (QInfty.homotopyToZero U)
    (QInfty.toImage U)

end contraction

end AlgebraicTopology.DoldKan.QInfty
