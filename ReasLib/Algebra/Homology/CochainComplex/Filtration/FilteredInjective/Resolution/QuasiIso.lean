/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Views
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.QuasiIso

/-!
# Quasi-Isomorphism API for Strict Filtered-Injective Resolutions

This leaf records the semantic content of the comparison carried by a strict filtered-injective
resolution at the bounded-complex level.  The filtered comparison is a finite filtered
quasi-isomorphism; consequently its graded-piece and underlying comparison maps are ordinary
quasi-isomorphisms.  The data maps themselves remain owned by `Resolution.Views`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]

end CochainComplex.FilteredInjectivePlus.Resolution
