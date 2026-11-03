/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.PresheafColimit
import StacksCheckRecall

universe u

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

export PresheafFormalSpectrum
  ( IsDirectedAffineYonedaColimit  )

/- Example 87.13.2: The presheaf formal spectrum is the weak-ideal Yoneda colimit. -/

end AlgebraicGeometry.AffineFormalAlgebraicSpace
