/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Comparison from the small étale site to the small pro-étale site

The comparison functor `ε : S.Etale ⥤ S.ProEt` is the change-of-property functor
along `Etale ≤ WeaklyEtale`, and `ε⁻¹` is the associated sheaf pullback.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- The comparison functor `ε : S_étale ⥤ S_proétale` induced by
`Etale ≤ WeaklyEtale`. -/
def etaleToProEt (S : Scheme.{u}) : S.Etale ⥤ S.ProEt :=
  MorphismProperty.Over.changeProp S etale_le_weaklyEtale le_rfl

end AlgebraicGeometry.Scheme.ProEt
