/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.DerivedCategory.Ext

/-!
# Derived Ext tools for quasicoherent complexes

This module reexports derived pullback for complexes with quasicoherent
cohomology and rank predicates for finite locally free scheme modules.
It also makes available the derived Ext notation, which expresses the
degree-`n` extension group as morphisms from the source to the target
shifted by `n`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
