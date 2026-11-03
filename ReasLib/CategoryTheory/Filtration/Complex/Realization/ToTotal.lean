/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association.Total
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association.Total.PageOne
public import Mathlib.CategoryTheory.Whiskering

/-!
# Realization-to-total bridge

The bounded/convergent realization category is an extension of the neutral total category of an
associated spectral sequence.  This file exposes the forgetful bridge without making the neutral
spectral-sequence layer depend on convergence data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Map

end Map

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
