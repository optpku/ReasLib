/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedModuleDescent
public import stacks_project.Chap85.Lemma_85_20_2_Adjunction

/-!
# Lemma 85.20.2

Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a
sheaf of rings, and let `K` be a hypercovering of `X`. For every `E` in
`D(O_X)`, the canonical derived-unit map `E ⟶ Ra_* La^* E` is an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering



variable (U : X) 
variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.20.2: For every object of the unbounded derived category of
module sheaves on `X.localization U`, the canonical derived unit of a
hypercovering of `U` is invertible. -/

end RingedSite.Hypercovering
