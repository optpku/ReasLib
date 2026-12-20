/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.Complete

/-!
# Homology of Filtered Homological Complexes

This file gives the induced-homology API for a homological complex in filtered objects.  The
shape-independent stage and graded-piece functors are owned by `HomologicalComplex/Functors`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}

namespace Homology

variable [CategoryWithHomology C]

/-- The homology map induced by inclusion of filtration stage `p` in degree `i`. -/
@[stacks 012E "stagewise homology map"]
noncomputable abbrev map
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) (i : ι) :
    (Stage.complex K p).homology i ⟶ (underlying K).homology i :=
  HomologicalComplex.homologyMap (Stage.inclusion K p) i

namespace Filtration

variable [HasImages C]

section ZeroObject

variable [HasZeroObject C]

end ZeroObject

section Complete

variable [HasCokernels C]

end Complete

end Filtration

end Homology

end HomologicalComplex.Filtered
end CategoryTheory
