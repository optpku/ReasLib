/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support

/-!
# Dimension of the fibrewise support of a scheme module

This module defines the Krull dimension of the support of a module after
pullback to a scheme-theoretic fibre.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The dimension of the support of the pullback of `F` to the fibre of `f`
over `s`. -/
noncomputable def fiberSupportDimension {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (s : S) : WithBot ℕ∞ :=
  topologicalKrullDim (moduleSupport ((Scheme.Modules.pullback (f.fiberι s)).obj F))

end AlgebraicGeometry.Scheme.Modules
