/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction

/-!
# Comparison morphism along a morphism of a groupoid fibration

A morphism `φ : x ⟶ y` of a category fibred in groupoids, lying over `a : U ⟶ V`,
induces a comparison morphism of small étale presheaves
`F|_{V_étale} ⟶ a_small,*(F|_{U_étale})`, whose component on an étale
neighborhood `V' → V` is `F(φ')` for the unique lift `φ' : x' ⟶ y'` of the
pullback square `U' = V' ×_V U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u a b

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
