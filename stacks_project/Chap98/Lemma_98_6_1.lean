/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Deformation
import StacksCheckRecall

/-!
# Predeformation functors of Rim-Schlessinger groupoid fibrations

If `X` is a category fibred in groupoids over `(Sch/S)_{fppf}` satisfying (RS),
then the functor `p : ℱ_{X, k, x0} ⟶ ArtinianLocalAlgCat Λ k` of 98.3.0.2 is a
deformation category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

/- Lemma 98.6.1: if `S` is locally Noetherian and `X` is a category fibred in
groupoids over `(Sch/S)_{fppf}` satisfying (RS), then for every finite-type field
`k` over `S` and every object `x0` of `X` over `Spec(k)`, the predeformation
functor `p : ℱ_{X, k, x0} ⥤ ArtinianLocalAlgCat Λ k` of 98.3.0.2 is a
deformation category. -/

end AlgebraicGeometry.GroupoidsOver.Predeformation
