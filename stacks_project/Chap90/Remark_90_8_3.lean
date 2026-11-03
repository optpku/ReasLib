/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.Comparison
import StacksCheckRecall

/-!
# Smoothness via essential surjectivity of the mixed fibre comparison

Chosen pushforwards characterize smoothness through the mixed categorical pullback,
either along all surjections or only along small extensions.
-/

@[expose] public section

open CategoryTheory

open scoped BasedFunctor

universe u v w v' w'

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

/- Remark 90.8.3: Smoothness is characterized by essential surjectivity of the
comparison induced by chosen pushforwards along every surjection. -/

end CategoryTheory.BasedFunctor
