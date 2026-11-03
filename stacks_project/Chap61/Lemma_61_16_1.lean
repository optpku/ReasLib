/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Sheafification
import StacksCheckRecall

/-!
# Lemma 61.16.1

On an affine weakly contractible object of the small pro-étale site, the
sheafification unit of a finite-product-preserving Type-valued presheaf is an
isomorphism.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

open AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.16.1: if `X` is a scheme and `F` is a Type-valued presheaf on
the small pro-étale site `X.ProEt` which preserves finite products, then
the sheafification unit `(toSheafify (topology X) F).app (op W)` is an
isomorphism whenever `W` is an affine weakly contractible object of
`X.ProEt`. -/

/- The sheafification unit of a finite-product-preserving Type-valued
presheaf on `X.ProEt` is bijective on sections over an affine weakly
contractible object. -/

