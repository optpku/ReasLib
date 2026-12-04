/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent

/-!
# Stalkwise morphism properties and affine descent

This module re-exports the construction that turns a property of ring maps,
such as injectivity, into a property of scheme morphisms by testing every
induced map on stalks. It also re-exports affine tools for descent of
source-local properties, including standard smooth, standard syntomic, and
standard étale morphisms and the corresponding site constructions.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
