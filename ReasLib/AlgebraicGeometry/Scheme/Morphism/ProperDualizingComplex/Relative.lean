/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Relative dualizing complexes for proper morphisms

This module brings together proper morphisms, the local theory of dualizing
complexes on Noetherian schemes, and tools for constructing right adjoints
to derived pushforward on complexes with quasi-coherent cohomology. Such a
right adjoint applied to the target's structure sheaf gives the relative
dualizing complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex

end AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
