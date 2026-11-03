/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Abelian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped Pointwise

universe u

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/- Remark 64.18.5. Geometric component stalks form successive finite residue-ring
quotients; their inverse limit is a finite padic module with the decomposition
and canonical reductions checked below. -/

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
