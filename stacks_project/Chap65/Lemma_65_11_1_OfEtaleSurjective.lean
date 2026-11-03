/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSurjective

/-!
# Algebraic spaces from representable étale-surjective atlases

An fppf sheaf on `Sch/S` equipped with a representable, surjective, and étale map from a
scheme over `S` is an algebraic space: the representable-diagonal axiom is automatic.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

