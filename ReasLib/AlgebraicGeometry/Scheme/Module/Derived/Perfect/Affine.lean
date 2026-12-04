/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Characterization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorDimension.Affine

/-!
# Perfect complexes on affine schemes

This module re-exports the characterizations of perfect complexes over rings
and on ringed spaces in terms of pseudo-coherence and finite Tor dimension.
It also brings together the affine interfaces for these two conditions and
the construction that associates a sheaf to a module.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

end AlgebraicGeometry.tilde
