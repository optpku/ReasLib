/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ProjFromSections
public import stacks_project.Chap27.Lemma_27_12_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) 

/- Lemma 27.14.1 (1): a graded homomorphism into the tensor-power section ring of an invertible
module determines a unique complete canonical morphism from its natural domain to `Proj 𝒜`,
together with the canonical comparison of integral graded algebra sheaves. -/

/- Lemma 27.14.1 (2): on an open where the positive degree-`d` image generates, the canonical
morphism and its degree-`d` comparison agree with the unique degree-open morphism and twist
isomorphism attached to the restricted Veronese section map. -/

end AlgebraicGeometry
