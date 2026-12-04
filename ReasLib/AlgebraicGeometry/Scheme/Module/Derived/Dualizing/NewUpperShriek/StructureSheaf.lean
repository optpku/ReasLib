/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf

/-!
# The structure sheaf in the coherent derived category

This module collects the coherence interface for scheme modules, the
bounded-below derived category with coherent cohomology, and the degree-zero
structure-sheaf complex from the quasicoherent derived category. These
interfaces provide the setup for using the structure sheaf as input to
exceptional inverse image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedCoh

end AlgebraicGeometry.Scheme.DerivedCoh
