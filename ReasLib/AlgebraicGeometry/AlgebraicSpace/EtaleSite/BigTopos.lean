/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Big
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations

/-!
# Big étale sheaf functors on algebraic spaces

A morphism of algebraic spaces induces inverse and direct image functors on
big étale sheaves through postcomposition and pullback on slice categories.
Inverse image also admits a lower-shriek left adjoint.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace AlgebraicSpace
namespace Etale
namespace Big

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end Big
end Etale
end AlgebraicSpace
end AlgebraicGeometry
