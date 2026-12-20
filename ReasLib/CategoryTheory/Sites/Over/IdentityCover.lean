/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Covers of the identity object in a slice site

This module gives the canonical correspondence between covers of `U` and covers of the identity
object `Over.mk (𝟙 U)` in the induced slice site `J.over U`.  It is useful whenever a construction
is naturally formulated over the slice site but its local data are indexed by base-site covers.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace GrothendieckTopology.Cover

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

/-- Regard a cover of `U` as a cover of the identity object in the slice site over `U`. -/
noncomputable def overIdentity {U : C} (S : J.Cover U) :
    (J.over U).Cover (Over.mk (𝟙 U)) :=
  ⟨(Sieve.overEquiv (Over.mk (𝟙 U))).symm S.1,
    GrothendieckTopology.overEquiv_symm_mem_over J (Over.mk (𝟙 U)) S.1 S.condition⟩

/-- Push a cover of the identity object in the slice site over `U` down to a cover of `U`. -/
noncomputable def baseOfOverIdentity {U : C}
    (S : (J.over U).Cover (Over.mk (𝟙 U))) : J.Cover U :=
  ⟨Sieve.overEquiv (Over.mk (𝟙 U)) S.1, (J.mem_over_iff S.1).1 S.condition⟩

end GrothendieckTopology.Cover

end CategoryTheory
