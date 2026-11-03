/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension
import StacksCheckRecall

/-!
# Fibre dimension at a point of a locally finite-type morphism

For a locally finite-type morphism of algebraic spaces, the relative dimension
at a source point is the sum of the dimension of the local ring of the fibre
and the residue-field transcendence degree, in the notation of
Definition 67.33.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.34.1: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Let `x` be a point of `|X|`. If `f` is locally of
finite type, then the relative dimension of `f` at `x` equals the dimension of
the local ring of the fibre of `f` at `x` plus the transcendence degree of
`x / f(x)`, in the notation of Definition 67.33.1. -/

/- If `f` has relative dimension `e` at `x`, fibre-stalk dimension `d` at `x`,
and residue-field transcendence degree `r` at `x`, then `e = d + r`. -/

/- On any étale scheme square over a locally finite-type morphism of algebraic
spaces, the local topological Krull dimension of the scheme-theoretic fibre
equals the Krull dimension of the fibre stalk plus the residue-field
transcendence degree. -/

end AlgebraicGeometry.AlgebraicSpace
