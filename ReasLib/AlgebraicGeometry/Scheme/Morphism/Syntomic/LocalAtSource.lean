/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Stability

/-!
# Locality and descent of syntomic morphisms

This module re-exports affine tools for source-local morphism properties
alongside the stability of syntomicity under composition and base change.
It also gathers descent of syntomicity along surjective syntomic morphisms
and along surjective flat morphisms locally of finite presentation.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Syntomic

end AlgebraicGeometry.Syntomic
