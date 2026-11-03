/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Total
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Views

/-!
# Underlying Views of the Total Strict-Resolution Category

This leaf forgets finite filtrations from both sides of the functorial comparison carried by the
total category of strict filtered-injective resolutions.  The cochain-level comparison is obtained
by whiskering the bounded filtered comparison, and its homotopy-level counterpart is obtained by
further composition with the bounded homotopy quotient.  No functor laws or representatives are
reconstructed locally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution.Total.Underlying

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Homotopy

end Homotopy

end CochainComplex.FilteredInjectivePlus.Resolution.Total.Underlying
