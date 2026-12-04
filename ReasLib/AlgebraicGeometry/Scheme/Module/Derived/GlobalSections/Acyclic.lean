/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Acyclic

/-!
# Derived global sections and acyclicity

This module re-exports derived global sections for quasi-coherent complexes and
acyclicity infrastructure for derived pushforward. The latter brings cohomological
dimension together with acyclic objects, for which higher right-derived functors
vanish.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.globalSections

end AlgebraicGeometry.Scheme.DerivedQCoh.globalSections
