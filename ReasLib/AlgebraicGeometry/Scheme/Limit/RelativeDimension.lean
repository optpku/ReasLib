/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Relative dimension, finite type, and inverse limits

This module re-exports results on inverse limits with affine transition
morphisms and the theory of finite-type scheme morphisms. It also exports
relative dimension for locally finite-type morphisms, including pointwise
bounds on fibre dimension and the condition that every nonempty fibre be
equidimensional of a fixed dimension.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit
