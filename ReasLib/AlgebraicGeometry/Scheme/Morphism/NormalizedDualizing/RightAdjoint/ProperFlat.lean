/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing

/-!
# Relative duality for proper flat morphisms

This module re-exports relative normalization of dualizing complexes together
with the right-adjoint and base change interfaces for derived pushforward of
quasicoherent complexes along proper flat morphisms. The imports also supply
relative perfectness and cohomology of derived modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo

end AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo
