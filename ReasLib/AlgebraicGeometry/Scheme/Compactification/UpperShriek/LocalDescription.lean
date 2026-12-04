/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine.BoundedBelow
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek

/-!
# Upper shriek on schemes and over rings

This module re-exports upper shriek defined using compactifications and
upper shriek for derived categories of modules over rings. It also exposes
the bounded-below quasi-coherent theory on affine schemes and the
bounded-below model of the right adjoint to derived pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

end AlgebraicGeometry.Scheme.Compactification.Of
