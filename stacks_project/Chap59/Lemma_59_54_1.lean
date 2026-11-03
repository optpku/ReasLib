/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_51_6_Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite

noncomputable section

universe w u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.54.1 (1): if `I` is injective on `X.Etale`, then positive Čech cohomology
of `f_* I` vanishes for every covering family of any `V` on `Y.Etale`. -/

/- Lemma 59.54.1 (2): if `I` is injective on `X.Etale`, then `f_* I` is acyclic
for `Γ(V, -)` on `Y.Etale`. -/

/- Lemma 59.54.1 (3): if `I` is injective on `X.Etale` and `g : Y ⟶ Z`, then
`f_* I` is acyclic for `g_*`. -/

end AlgebraicGeometry.Scheme
