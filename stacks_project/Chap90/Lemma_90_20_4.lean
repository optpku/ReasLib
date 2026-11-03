/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.TangentCriterion
import StacksCheckRecall

/-!
# Smoothness of a map of deformation categories from a smooth composite

If `F → G → H` are morphisms of categories cofibered in groupoids over
`ArtinianLocalAlgCat Λ k`, `F` and `G` are deformation categories, the
differential `TF → TG` is surjective, and `F → H` is smooth, then `F → G` is
smooth.
-/

open CategoryTheory
open scoped BasedFunctor Bicategory

universe u v w

/- Lemma 90.20.4: let `φ : F ⥤ᵇ G` and `ψ : G ⥤ᵇ H` be morphisms of categories
cofibered in groupoids over `ArtinianLocalAlgCat Λ k`. If `F` and `G` are deformation
categories, the map `TF → TG` given by `differential φ` is surjective, and `φ ⋙ ψ`
is smooth, then `φ` is smooth. -/

