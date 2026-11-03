/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts
import StacksCheckRecall

/-!
# Lift classes along fibre squares

In a category cofibered in groupoids over `ArtinianLocalAlgCat` satisfying (RS), a
fibre square with a surjective leg induces bijections on isomorphism classes of
lifts.
-/

@[expose] public section

open CategoryTheory
open Functor ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A A1 A2 A1' P Q : ArtinianLocalAlgCat Λ k}

/- Remark 90.17.4 (1): in a category cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` satisfying (RS), a fibre square with either `A1 ⟶ A` or
`A2 ⟶ A` surjective induces a bijection
`Lift(x, A1) × Lift(x, A2) ≃ Lift(x, A1 ×_A A2)` of isomorphism classes of lifts
of `x` along the two legs with isomorphism classes of lifts of `x` along
`π1 ≫ f1`. This is `liftsPullbackProdEquiv`. -/

/- Remark 90.17.4 (2): for a fixed lift `a1` of `x` along `A1 ⟶ A`, the same fibre
square induces a bijection `Lift(a1.domain, A1 ×_A A2) ≃ Lift(x, A2)` of
isomorphism classes of lifts of `a1.domain` along `π1` with isomorphism classes
of lifts of `x` along `A2 ⟶ A`. This is `liftsPullbackSliceEquiv`. -/

/- Remark 90.17.4 (3): a composite of fibre squares with both `A1' ⟶ A1` and
`A1 ⟶ A` surjective, together with a lift `a1` of `x` along `A1 ⟶ A`, induces a
bijection `Lift(a1.domain, A1' ×_A A2) ≃ Lift(a1.domain, A1') × Lift(x, A2)`.
This is `liftsPullbackCompEquiv`. -/

