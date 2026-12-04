/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Triple
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.ComplementMap
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.Objects

/-!
# Contraction triples and locally Noetherian test schemes

This module reexports the contraction triple and open complement modules,
together with the inclusion of locally Noetherian schemes over a base
`S` into the full subcategory of such schemes. The inclusion also
regards a morphism over `S` between two locally Noetherian schemes as
a morphism in that subcategory.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization AlgebraicGeometry.Scheme.Over

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

namespace Triple

end Triple

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
