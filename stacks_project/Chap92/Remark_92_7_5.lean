/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.StandardTriangle
public import stacks_project.Chap92.Remark_92_7_5_Resolution
import StacksCheckRecall

/-!
# Alternative construction of the fundamental triangle

Functorial standard resolutions over `A` give a differential short exact sequence
for an injective map `B → C`. Tensor base change computes the relative cotangent
complex, and the general case follows by passing through `B × C`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject
open Algebra.PolynomialSite

noncomputable section

universe u

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/- Remark 92.7.5: the differential short exact sequence of functorial standard
resolutions yields the fundamental triangle when the tower map is injective. -/

/- Remark 92.7.5 (1): injectivity makes each target standard term polynomial over
its source standard term. Both displayed resolutions are over `A`. -/

/- Remark 92.7.5 (2): reversal of arrows gives the cosimplicial polynomial squares. -/

/- Remark 92.7.5 (3): the tensor algebra and its canonical augmentation. -/

/- Remark 92.7.5 (4): the tensor augmentation is a resolution over `B`. -/

variable (n : SimplexCategoryᵒᵖ) (h_inj : Function.Injective (algebraMap B C))

/- Remark 92.7.5 (5): the canonical differential sequence is short exact in every degree. -/

/- Remark 92.7.5 (6): the right differential complex represents the relative cotangent complex. -/

/- Remark 92.7.5 (8): the product structure map is injective. -/
@[stacks 08SD] #check (Algebra.prod_algebraMap_injective B C :
  Function.Injective (algebraMap B (B × C)))

/- Remark 92.7.5 (9): the second product projection is flat. -/

/- Remark 92.7.5 (10): product comparison and extension along the second projection
recover the fundamental triangle for an arbitrary tower. -/

