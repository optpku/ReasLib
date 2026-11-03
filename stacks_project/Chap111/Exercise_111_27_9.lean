/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import StacksCheckRecall

@[expose] public section

universe u v

namespace ProjectiveSpectrum

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

/- Exercise 111.27.9 (1): the projective spectrum is empty when all sufficiently
high graded pieces vanish. -/

/- Exercise 111.27.9 (2): a graded domain with nonzero irrelevant ideal has
irreducible projective spectrum; in particular, this space is nonempty. -/

end ProjectiveSpectrum
