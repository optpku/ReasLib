/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Locus

/-!
# Relative dimension and Cohen--Macaulay loci

This module re-exports the relative-dimension framework for flat, locally
finitely presented morphisms with Cohen--Macaulay fibers, where the source
decomposes into open and closed pieces of constant relative dimension. It
also re-exports the pointwise Cohen--Macaulay locus of a scheme morphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
