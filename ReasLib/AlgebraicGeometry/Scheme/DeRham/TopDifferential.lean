/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Imports for direct images of top relative differentials

This module collects derived direct image of de Rham complexes and higher
direct images of modules on ringed sites. It also reexports smoothness,
properness, and relative dimension for the study of top relative forms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham
