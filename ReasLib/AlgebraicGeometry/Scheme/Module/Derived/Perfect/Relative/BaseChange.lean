/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback

/-!
# Relative perfectness and derived pullback

This module re-exports relative perfectness for derived modules over flat,
locally finitely presented scheme morphisms. It also exposes the unbounded
derived inverse image of module sheaves on ringed spaces, the functor used
to pull complexes back along the maps in a base-change square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsPerfectRelativeTo

end AlgebraicGeometry.Scheme.ModuleDerived.IsPerfectRelativeTo
