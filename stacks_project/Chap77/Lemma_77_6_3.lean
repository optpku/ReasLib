/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Purity.Etale
import StacksCheckRecall

/-!
# Lemma 77.6.3

Purity and relative associated points along an étale morphism of algebraic
spaces: purity transfers from an étale cover of the assassin, and conversely
the assassin is covered in the affine-local case.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 77.6.3 (1): the purity assertion in source clause (1). Let `Y` be an
algebraic space over a scheme `S`. Let `g : X' ⟶ X` be an étale morphism of
algebraic spaces over `Y`. Assume the structure morphisms `X' ⟶ Y` and
`X ⟶ Y` are decent and of finite type. Let `ℱ` be a finite type,
quasi-coherent `𝒪_X`-module. Let `y ∈ |Y|`. If `Ass_{X/Y}(ℱ) ⊆ g(|X'|)` and
`g*ℱ` is pure above `y`, then `ℱ` is pure above `y`.
Here `Ass_{X/Y}(ℱ)` is `relativeAssassin f ℱ` with structure map `f : X ⟶ Y`,
`g(|X'|)` is `Set.range (Points.map g)`, `g*ℱ` is `(pullback g).obj ℱ`, and
`X' ⟶ Y` is `g ≫ f`. -/

/- Lemma 77.6.3 (1): the universally-pure assertion in source clause (1). Let
`Y` be an algebraic space over a scheme `S`. Let `g : X' ⟶ X` be an étale
morphism of algebraic spaces over `Y`. Assume the structure morphisms
`X' ⟶ Y` and `X ⟶ Y` are decent and of finite type. Let `ℱ` be a finite
type, quasi-coherent `𝒪_X`-module. Let `y ∈ |Y|`. If `Ass_{X/Y}(ℱ) ⊆ g(|X'|)`
and `g*ℱ` is universally pure above `y`, then `ℱ` is universally pure
above `y`.
Here `Ass_{X/Y}(ℱ)` is `relativeAssassin f ℱ` with structure map `f : X ⟶ Y`,
`g(|X'|)` is `Set.range (Points.map g)`, `g*ℱ` is `(pullback g).obj ℱ`, and
`X' ⟶ Y` is `g ≫ f`. -/

/- Lemma 77.6.3 (2): source clause (2). Let `Y` be an algebraic space over a
scheme `S`. Let `g : X' ⟶ X` be an étale morphism of algebraic spaces over
`Y`. Assume the structure morphisms `X' ⟶ Y` and `X ⟶ Y` are decent and of
finite type. Let `ℱ` be a finite type, quasi-coherent `𝒪_X`-module. Let
`y ∈ |Y|`, and write `F = f⁻¹({y}) ⊂ |X|`. If `ℱ` is pure above `y`,
`g(|X'|)` contains `F`, and `Y` is affine local with closed point `y`, then
`Ass_{X/Y}(ℱ) ⊆ g(|X'|)`.
Here `F` is `Points.map f ⁻¹' {y}`, `g(|X'|)` is `Set.range (Points.map g)`,
`Ass_{X/Y}(ℱ)` is `relativeAssassin f ℱ`, affine-local means `IsAffine Y`
with `closedPoints (Points Y) = {y}`, and `X' ⟶ Y` is `g ≫ f`. -/

/- Lemma 77.6.3 (3): source clause (3). Let `Y` be an algebraic space over a
scheme `S`. Let `g : X' ⟶ X` be an étale morphism of algebraic spaces over
`Y`. Assume the structure morphisms `X' ⟶ Y` and `X ⟶ Y` are decent and of
finite type. Let `ℱ` be a finite type, quasi-coherent `𝒪_X`-module. Let
`y ∈ |Y|`, and write `F = f⁻¹({y}) ⊂ |X|`. If `ℱ` is pure above `y`, `ℱ` is
flat at all points of `F`, `g(|X'|)` contains `Ass_{X/Y}(ℱ) ∩ F`, and `Y` is
affine local with closed point `y`, then `Ass_{X/Y}(ℱ) ⊆ g(|X'|)`.
Here `F` is `Points.map f ⁻¹' {y}`, `g(|X'|)` is `Set.range (Points.map g)`,
`Ass_{X/Y}(ℱ)` is `relativeAssassin f ℱ`, flatness at points of `F` is
`flatOverAt ℱ f`, affine-local means `IsAffine Y` with
`closedPoints (Points Y) = {y}`, and `X' ⟶ Y` is `g ≫ f`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
