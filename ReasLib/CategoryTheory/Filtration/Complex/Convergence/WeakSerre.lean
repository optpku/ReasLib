/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.WeakSerre
public import ReasLib.CategoryTheory.Homology.SpectralSequence.WeakSerre

/-!
# Weak-Serre Devissage for Convergent Filtered Complexes

This leaf extends the core convergence API with closure results for weak Serre classes.  Keeping
these results separate prevents basic convergence consumers from importing devissage machinery.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe u v

namespace CategoryTheory
namespace FilteredComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HasFiniteFiltrations

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

end HasFiniteFiltrations
end FilteredComplex
end CategoryTheory
