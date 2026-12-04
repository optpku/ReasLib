/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Coherent
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Regular

/-!
# Perfect complexes and regular schemes

This module gathers the regularity criteria for schemes and the algebraic
interfaces for perfect complexes over regular rings. It also re-exports
affine and coherent approaches to perfectness, including affine
pseudo-coherence and Tor dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

namespace IsPerfect

end IsPerfect

end AlgebraicGeometry.RingedSpace.ModuleDerived
