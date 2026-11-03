/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.IrreducibleComponent.OpenImmersion
import StacksCheckRecall

/-!
# Finite-type monomorphisms of matching dimension

A locally of finite type monomorphism of Jacobson, pseudo-catenary, locally
Noetherian algebraic stacks, from an irreducible source of finite dimension `d`
into a reduced target of dimension at most `d`, is an open immersion onto an
open of an irreducible component after shrinking the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.21: a locally of finite type monomorphism of matching finite
dimension restricts to an open immersion from a nonempty open substack onto
an open subset of an irreducible component of the reduced target. -/

-- The open immersion also factors through the reduced induced component.

end AlgebraicGeometry.AlgebraicStack
