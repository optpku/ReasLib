/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology of a rescaled homological complex

The gauge comparison for a compatible source-degree unit family is functorial.  Whiskering it
with the canonical homology functor gives the reusable natural comparison used by chain,
cochain, and filtered-complex clients.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u t

namespace CategoryTheory.HomologicalComplex.Rescale

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
variable {ι : Type t} {c : ComplexShape ι}

namespace Homology

section Comparison

variable [CategoryWithHomology C]

/-- The homology comparison induced by a source-degree gauge, in a fixed degree. -/
@[stacks 0194 "source-degree rescaling homology natural comparison"]
noncomputable def natIso (s a : ι → (CatCenter C)ˣ)
    (ha : IsPotential (c := c) s a) (i : ι) :
    Units.functor (C := C) (c := c) s ⋙
        HomologicalComplex.homologyFunctor C c i ≅
      HomologicalComplex.homologyFunctor C c i :=
  Functor.isoWhiskerRight
      (Rescale.natIso (C := C) (c := c) s a ha)
      (HomologicalComplex.homologyFunctor C c i) ≪≫
    Functor.leftUnitor (HomologicalComplex.homologyFunctor C c i)

/-- The graded homology comparison induced by a source-degree gauge. -/
@[stacks 0194 "source-degree rescaling graded homology comparison"]
noncomputable def gradedNatIso (s a : ι → (CatCenter C)ˣ)
    (ha : IsPotential (c := c) s a) :
    Units.functor (C := C) (c := c) s ⋙
        HomologicalComplex.gradedHomologyFunctor C c ≅
      HomologicalComplex.gradedHomologyFunctor C c :=
  Functor.isoWhiskerRight
      (Rescale.natIso (C := C) (c := c) s a ha)
      (HomologicalComplex.gradedHomologyFunctor C c) ≪≫
    Functor.leftUnitor (HomologicalComplex.gradedHomologyFunctor C c)

namespace natIso

end natIso

namespace gradedNatIso

end gradedNatIso

end Comparison

end Homology

end CategoryTheory.HomologicalComplex.Rescale
