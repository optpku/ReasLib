/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion.Morphism

/-!
# Completion of a groupoid in functors

The completion of a groupoid in functors on `ArtinianLocalAlgCat` is the groupoid in
functors on `CompleteLocalAlgCat` obtained by completing the object and arrow functors
and the structure maps, transporting composition along the canonical pullback
comparison for set-valued completion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
