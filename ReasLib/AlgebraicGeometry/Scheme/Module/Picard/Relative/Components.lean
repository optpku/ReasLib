/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.FiberEulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Curve.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.CategoryTheory.RepresentablePresheaf

/-!
# Degree components of the relative Picard scheme

This file defines the relative-degree locus in the Picard functor, its represented
components, and their basic geometric properties for smooth projective curves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.RelativePicard

end AlgebraicGeometry.RelativePicard
