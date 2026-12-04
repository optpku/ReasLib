/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Relative dimension and differentials of smooth morphisms

This module re-exports pointwise upper bounds on fibre dimension and the
constant relative dimension condition for locally finite type morphisms, which
requires each nonempty fibre to be equidimensional of the prescribed dimension.
It also re-exports the theory of relative differentials for smooth morphisms,
whose rank at a point equals the local fibre dimension.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
