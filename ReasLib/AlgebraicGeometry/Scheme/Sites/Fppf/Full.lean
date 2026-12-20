/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation

/-!
# The full chosen big fppf site

All schemes form a chosen presentation with small fppf covering families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChosenBigFppfSite

/-- A presieve is a small fppf covering if it is the family of a universe-small fppf cover. -/
def smallCovering {target : Scheme.{u}} (family : Presieve target) : Prop :=
  ∃ cover : Scheme.Cover.{u} Scheme.fppfPrecoverage target,
    family = Presieve.ofArrows cover.X cover.f

end AlgebraicGeometry.ChosenBigFppfSite
