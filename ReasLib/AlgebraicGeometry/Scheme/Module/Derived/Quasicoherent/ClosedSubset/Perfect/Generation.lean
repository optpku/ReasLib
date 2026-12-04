/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Perfect.Compact

/-!
# Generation by perfect complexes with closed support

This module gathers the interfaces for studying generation in the derived
category of modules with quasi-coherent cohomology supported on a closed subset.
It re-exports closure and coproduct interfaces for this support condition and
the comparison between perfect and compact objects.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn
