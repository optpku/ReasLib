/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.AtPoint
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (V : S.affineOpens)
  (hsV : f x ∈ (V : S.Opens))

/- Lemma 29.30.10: syntomicity at a point is equivalent both to admitting a
standard syntomic affine neighborhood over any prescribed affine neighborhood
of the image and to the finite-presentation, flat-stalk, and complete-intersection
closed-fiber criterion. -/

/- The fixed-target affine-neighborhood criterion. -/

/- The intrinsic stalk-and-fiber criterion. -/

end AlgebraicGeometry.Scheme.Hom
