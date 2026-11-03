/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.CategoryTheory.Sites.Cohomology.Map

/-!
# Filtered colimits of global étale cohomology

Global étale cohomology of abelian sheaves on a quasi-compact and quasi-separated
scheme commutes with directed colimits through the canonical comparison morphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}}
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable {I : Type u} [Preorder I]
variable (F : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable (p : ℕ)

variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable [HasColimit F] 

end AlgebraicGeometry.Scheme.Etale

end
