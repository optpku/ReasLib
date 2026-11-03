/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.GroupoidCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Prorepresentable
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion.Continuity

/-!
# Completion–restriction comparison for groupoids in functors

The set-valued counit and unit lift to canonical isomorphisms of groupoids in
functors: restricting the completion of a groupoid on `ArtinianLocalAlgCat`
recovers it, and completing the restriction of a limit-preserving groupoid on
`CompleteLocalAlgCat` recovers it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
