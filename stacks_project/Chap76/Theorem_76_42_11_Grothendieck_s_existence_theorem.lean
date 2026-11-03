/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Completion.Existence
public import stacks_project.Chap76.Lemma_76_42_6_Hom
public import stacks_project.Chap76.«76_42_5_1_ProperSupport»
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (I : Ideal A) [IsAdicComplete I A]
variable {X : AlgebraicSpace (Spec (CommRingCat.of A))}

/- Theorem 76.42.11 (Grothendieck's existence theorem): in Situation 76.42.5,
the restricted completion functor 76.42.5.1 from coherent 𝒪_X-modules with
support proper over Spec A to coherent formal I 𝒪_X-modules whose first stage
has support proper over Spec A is an equivalence of categories. -/

/- Every coherent formal module along I 𝒪_X whose first stage has support
proper over Spec A lies in the essential image of restricted completion. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
