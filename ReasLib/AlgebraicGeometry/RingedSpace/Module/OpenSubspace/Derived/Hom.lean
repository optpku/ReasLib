/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- Local instance justification (proof-local temporary data): homologyAddEquivOfIso uses restrictedComplexOnOpen X U Ic as its injective representative; the named restriction theorem supplies exactly this K-injective proof.

/-!
# Derived Hom on open subspaces

This leaf combines the category-independent K-injective Hom-complex comparison with derived
restriction to an open subspace.  The root API is stated for arbitrary derived objects together
with chosen complex representatives; the chosen-preimage presentation is only a companion view.
-/

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

/- The intrinsic `K↾[U]` view is the source-facing target used throughout the chapter.  Keep this
companion next to the functorial form so clients do not rebuild the two endpoint transports. -/

end AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

end
