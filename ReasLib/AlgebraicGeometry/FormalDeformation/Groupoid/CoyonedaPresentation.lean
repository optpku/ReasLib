/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.AssociatedMorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Prorepresentable
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion
public import ReasLib.CategoryTheory.Groupoid.KernelPair.Quotient

/-! # Completed comparison maps for coyoneda presentations -/

@[expose] public section

open CategoryTheory CompleteLocalAlgCat Limits Opposite
open scoped BasedFunctor

noncomputable section

universe u

namespace CategoryTheory.GroupoidInFunctors

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

  {B : CompleteLocalAlgCat Λ k}  

end CategoryTheory.GroupoidInFunctors
