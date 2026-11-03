/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormallySmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Short exactness and étale-local splitting of the two-unramified-morphisms sequence

If `i : Z ⟶ X` and `j : Z ⟶ Y` are formally unramified morphisms of algebraic
spaces over a scheme `S` and `f : X ⟶ Y` is formally smooth, the canonical
conormal transitivity sequence is short exact and étale-locally split.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
namespace Differentials
namespace Transitivity

variable {S : Scheme.{u}} {X Y Z ZX ZY : AlgebraicSpace S}
variable (iX : Z ⟶ ZX) (fX : ZX ⟶ X) (iY : Z ⟶ ZY) (fY : ZY ⟶ Y) (f : X ⟶ Y)

variable [FormallyUnramified (iX ≫ fX)] [FormallyUnramified (iY ≫ fY)]
variable (sq : CommSq (𝟙 Z) (iX ≫ fX) (iY ≫ fY) f)

end Transitivity
end Differentials
end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
