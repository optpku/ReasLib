/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction

/-!
# Coborder factorization of immersions of algebraic spaces

An immersion `f : Z ⟶ X` of algebraic spaces has locally closed image in
`Points X`. Its coborder is therefore open, and `f` lifts uniquely through the
corresponding open subspace as a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsImmersion

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S}

variable (f : Z ⟶ X) [IsImmersion f]

end IsImmersion

end AlgebraicGeometry.AlgebraicSpace
