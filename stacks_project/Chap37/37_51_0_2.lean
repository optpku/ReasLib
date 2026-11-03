/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec.DerivedSections
public import stacks_project.Chap37.«37_51_0_1_ProjSpec»

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

open RingedSpace.Module.Derived Scheme.Hom.AbsoluteProjModel Scheme.Opens

namespace ProjSpec

/- 37.51.0.2: For a quasi-compact `P` and a quasi-coherent module `F` on `P`, the
derived sections of its pullback to `U` are isomorphic, over `A₀`, to the coproduct of
the derived sections of `F ⊗ 𝒪_P(m)` for `m : ℤ`. -/

end ProjSpec
end AlgebraicGeometry
