/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension.AffineSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

/- Lemma 59.95.7: if `K` is a field and `X` is an affine scheme of finite type
over `K`, `E_a` is the set of points `x` of `X.left` with
`SchemeOverField.baseFieldTrdegAt X x ≤ a`, and `F` is an abelian torsion sheaf
on `X.left` étale with `abelianSheafSupport F ⊆ E_a`, then
`IsZero ((Sheaf.functorH X.left.smallEtaleTopology b).obj F)` whenever
`(a : WithTop ℕ) + Scheme.cohomologicalDimension (Spec (CommRingCat.of K)) < b`. -/

end
