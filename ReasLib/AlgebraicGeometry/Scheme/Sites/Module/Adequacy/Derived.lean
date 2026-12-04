/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEquivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization

/-!
# Derived functors and affine adequacy

This module brings together affine comparison for adequate modules, additivity of
adjoints, and criteria for acyclicity for bounded derived functors. The latter
express right-derived acyclicity as vanishing in strictly positive degrees and
include the dual criteria for left derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor.RightDerived CategoryTheory.Limits
open AlgebraicGeometry Opposite

universe u

namespace SheafOfModules.AffineAdeq

end SheafOfModules.AffineAdeq
