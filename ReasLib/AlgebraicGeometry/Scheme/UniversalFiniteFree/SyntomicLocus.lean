/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.UniversalFiniteFree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Syntomicity and the universal finite free family

This module brings together the universal finite free projection and the theories
of syntomic and smooth morphisms. It exports the pointwise syntomic condition,
which tests the induced ring map on affine neighborhoods of a point and its image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace UniversalFiniteFreeAlgebra

end UniversalFiniteFreeAlgebra
