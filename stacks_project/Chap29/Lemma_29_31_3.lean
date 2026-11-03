/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
import ReasLib.AlgebraicGeometry.Scheme.Immersion
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

universe u

variable {Z X Z' X' : Scheme.{u}}
variable (f : Z ⟶ Z') (i : Z ⟶ X) (i' : Z' ⟶ X') (g : X ⟶ X')
variable [IsImmersion i] [IsImmersion i']
variable (sq : CommSq f i i' g)

/- Lemma 29.31.3: a commutative square of scheme immersions induces a canonical morphism from
the pullback of the upper conormal sheaf to the lower conormal sheaf. -/

/- On cotangent generators, the canonical comparison is induced by the ambient structure map. -/

/- The cotangent-generator formula uniquely characterizes the canonical comparison. -/

