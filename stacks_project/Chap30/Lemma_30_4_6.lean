/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.AffineBase
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

universe u

/- Lemma 30.4.6: let `f : X ⟶ S` be a quasi-separated and quasi-compact morphism of
schemes, with `S` affine. For any quasi-coherent `𝒪_X`-module `ℱ`, the
degree-`q` global cohomology of `ℱ` on `X` is isomorphic to the degree-zero global
cohomology on `S` of the higher direct image `R^q f_* ℱ`. -/

