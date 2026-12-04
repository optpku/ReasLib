/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CoherentBounded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Perfect pairing tools for proper duality

This module brings together proper duality, the bounded coherent derived-category
setup, and derived Ext over an affine base. It reexports the linear algebra of
perfect pairings, in which a bilinear map identifies each module with the dual
of the other.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded Scheme.Hom
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
