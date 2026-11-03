/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (𝒢 : Sheaf Y.smallEtaleTopology (Type v))
variable [((smallEtalePullback f).op).HasPointwiseLeftKanExtension 𝒢.1]
variable (U : X.Etale)

/- 59.36.1.1: the value of the small-étale inverse-image presheaf at `U/X`
is the colimit of `𝒢(V/Y)` over arrows `U/X ⟶ X ×_Y V/X`, represented by
the pointwise left Kan extension along `(smallEtalePullback f).op`. -/

end AlgebraicGeometry.Scheme
