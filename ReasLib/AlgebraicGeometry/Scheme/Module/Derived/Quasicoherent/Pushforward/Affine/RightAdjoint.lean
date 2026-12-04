/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension

/-!
# Affine pushforward and derived coextension of scalars

This module reexports the description of affine derived pushforward as an
equivalence through modules over the pushed-forward structure sheaf
followed by restriction of scalars. It collects tools for right adjoints
to derived pushforward and the coextension-of-scalars right adjoint to
restriction of scalars in derived categories of modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
