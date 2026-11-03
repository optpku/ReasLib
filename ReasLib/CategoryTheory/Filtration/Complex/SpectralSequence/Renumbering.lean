/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Realization
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.FromZero.Relation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Realization and Convergence After Spectral-Sequence Renumbering

The usual page-and-bidegree renumbering changes a sequence beginning at `E₁` into one beginning
at `E₂`. The predicates below retain the original sequence when it is known, and provide
existential convenience interfaces when only the renumbered sequence matters. They do not tie
renumbering to Ext or to a particular construction of the filtered complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace RealizesViaRenumbering

end RealizesViaRenumbering

end CategoryTheory.FilteredComplex.SpectralSequence

namespace CategoryTheory.FilteredComplex.Cohomology.Convergence

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace ConvergesViaRenumbering

end ConvergesViaRenumbering

namespace ConvergesAfterRenumbering

end ConvergesAfterRenumbering

end CategoryTheory.FilteredComplex.Cohomology.Convergence
