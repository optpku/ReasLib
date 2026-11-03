/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleQuotient

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u v

/- 106.13.9.1: the local maps descend to a unique global morphism to the
algebraic-space quotient, with the displayed squares commuting up to 2-isomorphism.
Here U is the small coproduct of Mi, P is the already-established relation R,
and the bottom maps are the canonical quotient summand maps. The relation
hypothesis expresses the preceding overlap factorization. Cartesianness is the
subsequent claim. -/

