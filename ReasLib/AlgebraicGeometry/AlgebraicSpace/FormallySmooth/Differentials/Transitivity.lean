/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormallySmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity of differentials for formally smooth algebraic-space morphisms

For composable morphisms of algebraic spaces, formal smoothness of the first
morphism makes the canonical transitivity sequence of relative differentials
short exact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Hom.Differentials.Transitivity

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace FormallySmooth

end FormallySmooth
end AlgebraicGeometry.AlgebraicSpace
