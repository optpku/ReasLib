/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Associated
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Associated.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Pullback coherence for associated twisted-section multiplication

The normalized comparison between pulled-back associated twisted-section sheaves and
quasicoherent modules respects the canonical multiplication by integral twists.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap
