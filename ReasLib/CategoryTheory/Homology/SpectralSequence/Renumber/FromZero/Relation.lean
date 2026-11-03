/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.FromZero
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded.FromZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Standard renumberings of zero-based spectral sequences

This file names the relation between a zero-based cohomological spectral sequence and any
`E₂`-sequence isomorphic to its standard page-and-bidegree renumbering.  Keeping this relation
beside `fromZero` lets convergence and realization APIs retain the original sequence without
repeating the intermediate page-one view.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.Renumber

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FromZero

end FromZero

namespace IsFromZero

end IsFromZero

end CategoryTheory.CohomologicalSpectralSequence.Renumber
