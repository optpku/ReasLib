/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.UniformizerRoot
public import ReasLib.RingTheory.Localization.Away.Relative

/-!
# Uniformizer roots and finite locally free morphisms

This module re-exports étale morphisms, operations on finite locally free morphisms, and relative
localization away from an element. It also re-exports the construction of a root of a discrete
valuation ring uniformizer by adjoining a solution to `X ^ n - C π`, together with the
ramification properties of the resulting extension.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
