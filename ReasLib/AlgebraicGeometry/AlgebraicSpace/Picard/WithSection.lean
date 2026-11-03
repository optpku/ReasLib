/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Tensor

/-!
# Picard category of a morphism of algebraic spaces with a chosen section

Objects are quadruples `(T, h, L, α)` consisting of a Picard object of `f`
together with a trivialization `α : O_T ≅ σ_T^* L` of the pullback along the
section of the fibre. Morphisms are Picard morphisms compatible with the
trivializations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Picard
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard.WithSection

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Picard.WithSection
