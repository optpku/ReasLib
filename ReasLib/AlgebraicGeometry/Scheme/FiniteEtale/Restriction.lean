/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Imports for restriction of finite étale covers

This module re-exports the category of finite étale covers, its base-change
functor, and closed immersions of schemes. In particular, pulling back along a
closed immersion gives restriction from the ambient scheme to the closed subscheme.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
