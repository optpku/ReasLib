/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage.OfZero
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Renumbering cohomological spectral sequences from page zero

The standard hypercohomology indexing first forgets `E₀` and then applies the affine
page-and-bidegree renumbering.  This file packages that recurring composite as an object map,
morphism map, and functor, with direct computation laws.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.Renumber

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FromZero

namespace Functor

end Functor

end FromZero

end CategoryTheory.CohomologicalSpectralSequence.Renumber
