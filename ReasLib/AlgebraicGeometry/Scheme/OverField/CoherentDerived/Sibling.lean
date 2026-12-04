/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Sibling

/-!
# Imports for coherent derived categories of schemes over a field

This module gathers the interfaces for schemes over a field, coherent modules on
ringed spaces, and bounded derived categories. It also re-exports projective,
proper, and smooth morphisms and the categorical interface for fully faithful functors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace

universe wA vD uD u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
