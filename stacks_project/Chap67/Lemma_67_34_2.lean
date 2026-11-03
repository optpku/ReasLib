/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ResidueFieldTrdeg.Composition

/-!
# Additivity of relative dimensions for morphisms of algebraic spaces

Relative dimension at a point is subadditive under composition of locally
finite-type morphisms of algebraic spaces, and is additive when the induced
map of fibres over a field-valued point is flat. Residue-field transcendence
degree is additive without a flatness hypothesis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.34.2 (1): Let `S` be a scheme and let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S`, both locally of finite type. If `f`
has relative dimension `d` at a point `x` of `X` and `g` has relative dimension
`e` at `Points.map f x`, then `f ≫ g` has relative dimension at most `d + e`
at `x`. -/

/- Lemma 67.34.2 (2): In the same setting, `f ≫ g` has relative dimension
exactly `d + e` at `x` if for some morphism `Spec(k) ⟶ Z` from the spectrum of
a field in the class of `Points.map (f ≫ g) x` the induced map `X_k ⟶ Y_k` of
fibres is flat at a point of `X_k` lifting `x`. -/

/- Equality in Lemma 67.34.2 (1) also holds if `f` itself is flat at `x`. -/

/- Lemma 67.34.2 (3): In the same setting, the residue-field transcendence
degree of `x` over `Points.map (f ≫ g) x` equals the sum of the residue-field
transcendence degree of `x` over `Points.map f x` and that of `Points.map f x`
over `Points.map (f ≫ g) x`. -/

end AlgebraicGeometry.AlgebraicSpace
