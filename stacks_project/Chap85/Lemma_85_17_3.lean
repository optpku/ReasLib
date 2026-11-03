/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.DerivedDescent

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [h_eq : HasEqualizers C] [h_pb : HasPullbacks C]
include h_eq h_pb

variable [HasSheafify J AddCommGrpCat.{max w u v}]

/- Lemma 85.17.3: For a site with equalizers and fibre products and a hypercovering,
the canonical map `E ⟶ Ra_* a⁻¹ E` is an isomorphism for every `E ∈ D(C)`. -/

end CategoryTheory.SemiRepresentableFamily
