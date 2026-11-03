/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedAdjunction

/-!
# Unbounded derived module descent for terminal hypercoverings
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]

end RingedSite.Localization.AtSimplicialSR
