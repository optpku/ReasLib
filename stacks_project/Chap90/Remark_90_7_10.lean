/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap90.Remark_90_7_10_Adjunction
public import stacks_project.Chap90.Remark_90_7_10_Functors
public import stacks_project.Chap90.Remarks_90_5_2_Grothendieck
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Remark 90.7.10: completion and restriction on cofibered sets are adjoint in the
usual categorical sense. We use the covariant set-valued functor presentation of
cofibered sets, as in the source's identification with the image of the discrete
realization functor. Restriction is left adjoint to completion. -/

/- The functorial hom-set bijection has restriction in its source and completion
in its target. -/

/- The canonical map from restriction of completion to the original functor is
an isomorphism. -/

section CofiberedSets

variable {C : Type u} [Category.{v} C]

/- CofSet(C) is presented by covariant set-valued functors. Their discrete
realization in cofibered groupoids is fully faithful, and the source identifies
the functor category with its image. -/

end CofiberedSets
