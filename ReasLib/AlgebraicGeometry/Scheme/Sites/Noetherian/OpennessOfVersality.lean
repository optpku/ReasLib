/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.VersalAt

/-!
# Openness of versality for Type-valued functors

A Type-valued functor on locally Noetherian schemes over a locally Noetherian
base satisfies openness of versality when versality of a section at a finite
type point spreads to every finite type point of some open neighbourhood.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace (ofOver homOnLocallyNoetherian)

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Over

namespace OpennessOfVersality

end OpennessOfVersality

end AlgebraicGeometry.Scheme.Over
