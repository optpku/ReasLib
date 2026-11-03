/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Alteration
import StacksCheckRecall

/-!
# Alterations and generically finite morphisms

A proper dominant morphism of integral algebraic spaces is an alteration if
and only if it satisfies any of the equivalent generically finite conditions
of Lemma 72.5.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.8.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a proper dominant
morphism of integral algebraic spaces over `S`. Then `f` is an alteration if
and only if any of the equivalent conditions (1)–(6) of Lemma 72.5.1 hold. -/

/- A proper dominant morphism of integral algebraic spaces is an alteration
if and only if the residue-field transcendence degree at a generic point is
`0`. -/

/- A proper dominant morphism of integral algebraic spaces is an alteration
if and only if it is finite over some nonempty affine open of the target. -/

end AlgebraicGeometry.AlgebraicSpace
