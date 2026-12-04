/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.RingTheory.Depth
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteLength
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude.Ext
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom

/-!
# Ext and normalized dualizing complexes

This module re-exports module depth and Krull dimension together with the
finite-length setup for normalized dualizing complexes. It also exposes derived
internal Hom and Ext criteria for bounding the degrees of injective resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DerivedExt ENat

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
