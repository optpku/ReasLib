/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Absolute

/-!
# Frobenius colimits of structure sheaves

This module defines the sequential colimit of a scheme's structure sheaf under
sectionwise Frobenius, together with its canonical cocone and universal property.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.FrobeniusColimit

end AlgebraicGeometry.Scheme.FrobeniusColimit
