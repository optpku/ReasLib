/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u}) (n : ℕ)

/- Lemma 85.2.5 (1): the functor `X_{n,Zar} ⥤ X_Zar`, `U ↦ U`, is continuous. -/

/- Lemma 85.2.5 (2): the functor `X_{n,Zar} ⥤ X_Zar`, `U ↦ U`, is cocontinuous. -/

/- Lemma 85.2.5 (3): `g_n⁻¹` associates to a sheaf `F` on `X_Zar` the sheaf `F_n` on
`X_n`. -/

/- Lemma 85.2.5 (4): `g_n⁻¹ : Sh(X_Zar) ⥤ Sh(X_n)` has a left adjoint
`g^{Sh}_{n!}`. -/

/- Lemma 85.2.5 (5): `g^{Sh}_{n!}` commutes with finite connected limits. -/

/- Lemma 85.2.5 (6): `g_n⁻¹ : Ab(X_Zar) ⥤ Ab(X_n)` has a left adjoint `g_{n!}`. -/

/- Lemma 85.2.5 (7): `g_{n!}` is exact. -/

end CategoryTheory.SimplicialObject
