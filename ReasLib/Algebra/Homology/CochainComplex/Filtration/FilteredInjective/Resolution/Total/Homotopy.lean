/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Total
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Views

/-!
# Homotopy View of the Total Category of Filtered-Injective Resolutions

This file applies the canonical bounded-below homotopy quotient to the source, target, and
comparison on the total category of strict filtered-injective resolutions.  It introduces no
resolution choices or localization data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution.Total.Homotopy

variable {C : Type u} [Category.{v} C] [Abelian C]

end CochainComplex.FilteredInjectivePlus.Resolution.Total.Homotopy
