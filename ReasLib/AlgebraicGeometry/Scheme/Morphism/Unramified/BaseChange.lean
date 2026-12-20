/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.LocalCriterion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change of Unramified Morphisms

Unramified and G-unramified morphisms are stable under base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S S' : Scheme.{u}}

/-- Unramified morphisms are stable under arbitrary base change. -/
instance unramified_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @Unramified where
  of_isPullback sq hf :=
    { toFormallyUnramified := MorphismProperty.of_isPullback sq hf.toFormallyUnramified
      toLocallyOfFiniteType := MorphismProperty.of_isPullback sq hf.toLocallyOfFiniteType }

/-- The pullback of an unramified morphism along any morphism is unramified. -/
@[stacks 02GA]
instance unramified_pullback_snd (f : X ⟶ S) [Unramified f] (g : S' ⟶ S) :
    Unramified (pullback.snd f g) :=
  MorphismProperty.of_isPullback (P := @Unramified)
    (IsPullback.of_hasPullback f g) inferInstance

/-- G-unramified morphisms are stable under arbitrary base change. -/
instance gUnramified_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @GUnramified where
  of_isPullback sq hf :=
    { toFormallyUnramified := MorphismProperty.of_isPullback sq hf.toFormallyUnramified
      toLocallyOfFinitePresentation :=
        MorphismProperty.of_isPullback sq hf.toLocallyOfFinitePresentation }

/-- The pullback of a G-unramified morphism along any morphism is G-unramified. -/
@[stacks 02GA]
instance gUnramified_pullback_snd (f : X ⟶ S) [GUnramified f] (g : S' ⟶ S) :
    GUnramified (pullback.snd f g) :=
  MorphismProperty.of_isPullback (P := @GUnramified)
    (IsPullback.of_hasPullback f g) inferInstance

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
