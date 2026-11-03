/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Classical
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Smooth

/-!
# Smoothness of restricted coyoneda of a complete local algebra

For `R` in `Ĉ_Λ`, smoothness of `underline R |_{C_Λ}` is equivalent to
maximal-adic formal smoothness and the flat closed-fiber criteria over the
image field of the base. In the classical case these are also equivalent
to a finite-variable power series presentation over the base.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat
open scoped TensorProduct

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

/- Lemma 90.9.3. The four smoothness conditions for a complete local algebra are equivalent. -/

variable [IsClassical Λ k] (R : CompleteLocalAlgCat Λ k)

end CompleteLocalAlgCat
