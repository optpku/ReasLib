/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Example_65_14_8_Action
public import stacks_project.Chap65.Example_65_14_8_Space
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Example 65.14.8 (1): for a characteristic-zero field, the lifted integers act on the
canonical affine line by translation. -/

/- Example 65.14.8 (2): a nonidentity translation fixes precisely the generic point. -/

/- Example 65.14.8 (3): characteristic zero gives an injective action on the generic residue
field. -/

/- Example 65.14.8 (4): the quotient is the fppf sheaf of the translation action. -/

/- Example 65.14.8 (5): the generic point maps canonically to the quotient sheaf. -/

/- Example 65.14.8 (6): the generic point does not factor through a monomorphism from a field
spectrum. -/

/- Example 65.14.8 (7): a monomorphic factorization has an isomorphic intervening field
spectrum. -/

/- Example 65.14.8 (8): the generic-point morphism is not a monomorphism. -/

/- Example 65.14.8 (9): the self-pullback is the coproduct indexed by the lifted integers. -/

