/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action

/-!
# Characterizations of pseudo-torsors under group algebraic spaces

An algebraic space with a `G`-action is a pseudo `G`-torsor if and only if, for every
scheme `T` over `B`, the group `G(T)` acts uniquely transitively on `X(T)`. This is the
scheme-points specialization of `Mod.isPseudoTorsor_iff_forall_existsUnique_smul`. A
pseudo `G`-torsor is trivial if and only if `X ⟶ B` is a split epimorphism, equivalently
admits a section.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ModObj

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

end AlgebraicGeometry.GroupAlgebraicSpace
