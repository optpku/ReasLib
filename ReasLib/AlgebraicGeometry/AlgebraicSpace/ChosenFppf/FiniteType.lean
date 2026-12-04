/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Finite-type morphisms of schemes and the chosen big fppf site

This module re-exports the theory of finite-type morphisms of schemes. It also
re-exports the framework for algebraic spaces, representability by algebraic
spaces, and étale morphisms of sheaves on a chosen big fppf site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry
end
