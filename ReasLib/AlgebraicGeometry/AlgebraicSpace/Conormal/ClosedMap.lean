/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback

/-!
# Conormal modules for closed immersions

This module reexports quotients of modules by ideal sheaves, inverse-image
ideals on algebraic spaces, and categorical tools for commutative squares and
preservation of kernels. For a closed immersion with defining ideal `I`, the
quotient of `I` by `I²` is its conormal module, and the inverse-image ideal
defines the pulled-back immersion.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

namespace Hom.Conormal

end Hom.Conormal
end AlgebraicGeometry.AlgebraicSpace
