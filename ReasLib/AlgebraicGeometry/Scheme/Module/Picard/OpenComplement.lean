/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.OpenComplement.Discrete

/-!
# Picard extension across a discrete open complement

This leaf applies the reusable open-complement conditions to invertible scheme
modules and Picard pullback.  The nonvanishing open is the existing canonical
`Modules.Invertible.sectionNonvanishingOpen`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenComplement

variable {X : Scheme.{u}}

section

variable (U : X.Opens)

end

end AlgebraicGeometry.Scheme.OpenComplement
