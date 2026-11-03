/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.StandardShrinking.Existence
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint.StandardShrinking

variable {S : Scheme.{u}} {X : Over S} {ℱ : X.left.Modules}
  [LocallyOfFiniteType X.hom] [ℱ.IsQuasicoherent] [ℱ.IsFiniteType] {x : X.left}

/- Lemma 38.4.7 (1): restricting to a prescribed standard-open neighbourhood
of the base point gives a standard shrinking whose four opens are the corresponding
inverse images. -/

/- Lemma 38.4.7 (2): any standard-open neighbourhood of the distinguished model
point becomes the model open of a standard shrinking after restriction over its base. -/

/- Lemma 38.4.7 (3): every open neighbourhood of the distinguished source point
contains the source open of a standard shrinking. -/

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint.StandardShrinking
