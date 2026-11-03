/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.TwoFibreProduct
import StacksCheckRecall

open CategoryTheory ArtinianLocalAlgCat Functor
open CofiberedCategoryOver.Groupoids
open scoped Bicategory BasedFunctor

universe u

/- Lemma 90.20.2: tangent injectivity and infinitesimal-automorphism surjectivity for a
morphism of deformation categories imply smoothness of the canonical comparison of
two-fibre products. -/

