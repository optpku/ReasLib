/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Ext

/-!
# Perfect duality and derived Ext

This module re-exports duality for perfect complexes in the closed monoidal
derived category of module sheaves on a ringed space. It also exports the Ext
interface for derived scheme modules with quasi-coherent cohomology. These
interfaces bring together the internal Hom and the groups of maps into
cohomological shifts used in cohomology detection.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
