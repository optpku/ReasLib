/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.Separation
import StacksCheckRecall

/-!
# Separating finitely presented closed subspaces by admissible blowups

On a quasi-compact quasi-separated algebraic space, finitely presented closed
subspaces that miss a quasi-compact open become disjoint after a `U`-admissible
blowup, as do the closures of disjoint constructible closed subsets of `|U|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.14.2 (1). Let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `U ⊂ X` be a quasi-compact open.
If `Z₁, Z₂ ⊂ X` are closed subspaces of finite presentation such that
`Z₁ ∩ Z₂ ∩ U = ∅`, then there exists a `U`-admissible blowing up `X' ⟶ X`
such that the strict transforms of `Z₁` and `Z₂` are disjoint. -/

/- Lemma 81.14.2 (2). Let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `U ⊂ X` be a quasi-compact open.
If `T₁, T₂ ⊂ |U|` are disjoint constructible closed subsets, then there is a
`U`-admissible blowing up `X' ⟶ X` such that the closures of `T₁` and `T₂`
are disjoint. -/

end AlgebraicGeometry.AlgebraicSpace
