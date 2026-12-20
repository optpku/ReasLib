/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.StandardSmooth
public import ReasLib.RingTheory.RingHom.IndSmooth.Basic

/-!
# Ind-standard-smooth ring maps

This leaf defines filtered colimits of standard-smooth maps using the same
common-universe ring-hom lift as ind-smoothness.
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u v

namespace RingHom

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- A ring homomorphism is ind-standard-smooth if its common-universe lift is
a filtered colimit of standard-smooth morphisms. -/
@[stacks 07CI]
abbrev IndStandardSmooth (f : R →+* A) : Prop :=
  CategoryTheory.MorphismProperty.ind.{max u v, max u v, max u v + 1}
    (toMorphismProperty IsStandardSmooth) (CommRingCat.ofHom f.ulift.{v, u})

namespace IndSmooth

end IndSmooth

end RingHom
