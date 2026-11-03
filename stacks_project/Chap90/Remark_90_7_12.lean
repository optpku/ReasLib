/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory FormalObject CompleteLocalAlgCat
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

/- Remark 90.7.12 (1): evaluation on identity truncations is an equivalence from
morphisms of the restricted representable to the completion fibre. Truncation `n`
uses the power `n + 1`, shifting the source's positive-exponent convention. -/

variable  
  (R : CompleteLocalAlgCat Λ k)

/- Remark 90.7.12 (2): the forward functor is completion followed by cofibered
2-Yoneda evaluation at the identity. -/

/- Remark 90.7.12 (3): the explicit inverse pushes the nilpotency stage forward
along the unique quotient factor of each Artinian test map. -/

/- Remark 90.7.12 (4): the cofibered Yoneda section sends a formal object to its
chosen pushforwards along all complete-local test maps. -/

/- Remark 90.7.12 (5): restriction of the Yoneda section followed by evaluation
is isomorphic to the explicit nilpotency-pushforward inverse. -/

/- Remark 90.7.12 (6): the Yoneda section is isomorphic to completion of the
explicit inverse. -/

