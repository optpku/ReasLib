/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian

/-!
# Pseudo-catenary algebraic stacks

An algebraic stack is pseudo-catenary when it admits a surjective smooth atlas
from a universally catenary scheme. This is an existential atlas substitute for
the missing étale-local notion of a catenary stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsPseudoCatenary

end IsPseudoCatenary

end AlgebraicGeometry.AlgebraicStack
