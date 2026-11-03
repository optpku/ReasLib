/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.CategoryTheory.Fibered.RestrictionComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Groupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing finite-presentation, flat, proper algebraic spaces

Restriction along a thickening-affine pushout of schemes is an equivalence
on the fibre categories of finite-presentation, flat, proper algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits
open AlgebraicGeometry.AlgebraicSpace.Spaces

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces
namespace FpFlatProperGroupoids

end FpFlatProperGroupoids
end AlgebraicGeometry.AlgebraicSpace.Spaces
