/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Forgetful functors for finite étale schemes

For a base scheme `X`, `toOver` sends a finite étale cover to its structure
morphism in the slice category `Over X`. Composing with the forgetful functor
from the slice gives `toScheme`, which sends the cover to its source scheme
and a morphism of covers to the underlying scheme morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- The forgetful functor from finite étale schemes over `X` to `Over X`. -/
abbrev toOver (X : Scheme.{u}) : FiniteEtale X ⥤ CategoryTheory.Over X :=
  MorphismProperty.Over.forget finiteEtaleMorphism (⊤ : MorphismProperty Scheme.{u}) X

/-- The composite of `toOver X` with the slice forgetful functor to schemes. -/
abbrev toScheme (X : Scheme.{u}) : FiniteEtale X ⥤ Scheme :=
  toOver X ⋙ CategoryTheory.Over.forget X

end AlgebraicGeometry.Scheme.FiniteEtale
