/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup.IsScheme
import StacksCheckRecall

/-!
# Scheme-ness of automorphism groups of field-valued points

The automorphism group algebraic space of a field-valued point of an algebraic
stack is a scheme whenever the object diagonal or the inertia morphism
satisfies a listed separation or quasi-finiteness hypothesis, or the stack is
quasi-DM.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace automorphismGroup

namespace IsScheme

/- Lemma 101.19.1 (1): If the object diagonal `diagonal X : X ⟶ X ×_S X` is
quasi-separated, then the automorphism group algebraic space of a field-valued
point is a scheme. -/

/- Lemma 101.19.1 (2): If the object diagonal `diagonal X : X ⟶ X ×_S X` is
locally separated, then the automorphism group algebraic space of a field-valued
point is a scheme. -/

/- Lemma 101.19.1 (3): If `X` is quasi-DM, then the automorphism group
algebraic space of a field-valued point is a scheme. -/

/- Lemma 101.19.1 (4): If the inertia morphism `Inertia.forget X : I_X ⟶ X` is
quasi-separated, then the automorphism group algebraic space of a field-valued
point is a scheme. -/

/- Lemma 101.19.1 (5): If the inertia morphism `Inertia.forget X : I_X ⟶ X` is
locally separated, then the automorphism group algebraic space of a field-valued
point is a scheme. -/

/- Lemma 101.19.1 (6): If the inertia morphism `Inertia.forget X : I_X ⟶ X` is
locally quasi-finite, then the automorphism group algebraic space of a
field-valued point is a scheme. -/

end IsScheme

end automorphismGroup

end AlgebraicGeometry.AlgebraicStack
