/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.StandardResolution
public import ReasLib.CategoryTheory.Sites.CosimplicialEvaluation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Evaluation
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

/-!
# Standard affine resolutions and `Lπ_!` on algebraic spaces

Remark 92.27.2 records the functorial standard affine object `A_{•,U}` in the fibre of
`C_{X/Λ}` over an étale `U`, the pointlike mapping-space hypothesis of Lemma 21.39.7, and
the computation of `Lπ_!(F)` by evaluating an abelian sheaf `F` on `A_{•,U}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open scoped Simplicial

noncomputable section

universe u w q

variable (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ))

/- Remark 92.27.2 (1): for `U` in `X_étale`, the standard polynomial resolution of `𝒪_X(U)`
over `Λ` yields the functorial cosimplicial object `A_{•,U}` of the fibre of `C_{X/Λ}` over
`U`, with `A_{n,U} = Spec(P_{n,U})`. -/

/- Remark 92.27.2: the affine target in each degree is the spectrum of the actual
standard-resolution term. -/

/- Remark 92.27.2: the cosimplicial object is over the constant chart and hence lies in
the actual projection fiber. -/

/- Remark 92.27.2 (2): `A_{•,U}` is a cosimplicial object of the fibre as in Cohomology on
Sites, Lemma 21.39.7. -/

variable [UnivLE.{u + 1, w}]
variable [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{w}]
variable [HasSheafify (topology Λ X) AddCommGrpCat.{w}]

variable (F : Sheaf (topology Λ X) AddCommGrpCat.{w})

/- Remark 92.27.2: evaluation defines the complex of presheaves on the étale site. -/

/- Remark 92.27.2 (3): for an abelian sheaf `F` on `C_{X/Λ}`, the cohomology of the
presheaf complex `U ↦ F(A_{•,U})` computes the homology of `F` on the fibre category. -/

section Projective
variable [HasProjectiveResolutions (Sheaf (topology Λ X) AddCommGrpCat.{w})]

/- Remark 92.27.2 (4): sheafification of that homology computes `L_n π_!(F)`, by Cohomology
on Sites, Lemma 21.40.2. -/

end Projective

/- Remark 92.27.2: the term in cochain degree `-n` is the associated sheaf of
degree-`n` evaluation. -/

variable [HasDerivedCategory.{q} (Sheaf (topology Λ X) AddCommGrpCat.{w})]
variable [HasDerivedCategory.{q} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{w})]

/- Remark 92.27.2 (5): equivalently, the complex of sheaves whose term in degree `-n` is the
sheafification of `U ↦ F(A_{n,U})` computes `Lπ_!(F)`. -/

/- Remark 92.27.2: without projective resolutions, sheafified degree-`n` homology is
degree-`-n` homology of total left-derived projection lower shriek. -/

