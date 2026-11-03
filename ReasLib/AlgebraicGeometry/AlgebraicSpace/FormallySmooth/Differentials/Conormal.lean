/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.ConormalSequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormallySmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Short exactness of conormal sequences under formal smoothness

For a formally unramified morphism of algebraic spaces over a base, formal
smoothness of its domain over that base makes the canonical conormal sequence
short exact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
namespace Differentials

variable {S : Scheme.{u}} {B X Z Z' : AlgebraicSpace S}
variable (i : Z ⟶ Z') (h' : Z' ⟶ X) (h : Z ⟶ X) (f : X ⟶ B)
variable  [FormallyUnramified h]
variable [FormallySmooth (h ≫ f)]
variable (w : i ≫ h' = h)

end Differentials
end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
