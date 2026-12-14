/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.RingTheory.RingHom.Syntomic.LocalCompleteIntersection
public import ReasLib.RingTheory.Gorenstein.Ring

/-!
# Base change for dualizing complexes

This module collects the public imports for dualizing complexes and extension of scalars
in the derived category along faithfully flat ring maps. It also brings together syntomic
and local complete intersection ring maps and the Gorenstein condition for Noetherian rings,
which is tested at every prime localization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
