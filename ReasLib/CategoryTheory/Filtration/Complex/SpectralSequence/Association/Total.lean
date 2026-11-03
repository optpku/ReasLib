/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.AssociationMorphism

/-!
# Total category of associated spectral sequences

This file owns the neutral categorical layer for a filtered complex together with a chosen
associated cohomological spectral sequence.  Boundedness, finiteness, convergence, and application
specific page identifications belong to extensions such as `Realization`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex.AssociatedSpectralSequence

namespace Total

namespace Hom

end Hom

end Total

end CategoryTheory.FilteredComplex.AssociatedSpectralSequence
