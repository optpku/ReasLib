/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ProRealization
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Reconstruction

/-!
# Imports for reconstruction from coherent modules

This module collects the coherent functor extension and quasi-coherent
reconstruction interfaces. The functor extension imports provide the
pro-object associated to the successive quasi-coherent stages of a coherent
formal module, along with additive and exact functors and preservation of
filtered colimits and cofiltered limits.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
