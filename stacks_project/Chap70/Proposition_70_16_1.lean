/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Finite
import StacksCheckRecall

/-!
# Finite scheme covers of quasi-compact quasi-separated algebraic spaces

A quasi-compact quasi-separated algebraic space admits a surjective finite
morphism of finite presentation from a scheme, which may be chosen to factor
Zariski-locally through any given surjective étale morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Proposition 70.16.1 (1): Let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. There exists a surjective finite
morphism `Y ⟶ X` of finite presentation where `Y` is a scheme. -/

/- Proposition 70.16.1 (2): Let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Given a surjective étale morphism
`U ⟶ X` we may choose a surjective finite morphism `Y ⟶ X` of finite
presentation with `Y` a scheme such that for every `y ∈ Y` there is an open
neighbourhood `V ⊂ Y` such that `V ⟶ X` factors through `U`. -/

end AlgebraicGeometry.AlgebraicSpace
