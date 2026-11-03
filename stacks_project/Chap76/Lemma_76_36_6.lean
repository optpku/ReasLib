/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Stein.Normal
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.36.6. A proper morphism from a reduced algebraic space to an integral
normal algebraic space, whose generic points dominate and whose generic fibre has
only the residue field as global sections, induces an isomorphism on the structure
sheaf direct image and has geometrically connected fibres. -/

