/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.OpenImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.Scheme.GeometricPoint

universe u

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y)
variable [IsOpenImmersion j] [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (ybar : GeometricPoint Y)

/- Remark 63.4.6 (Covariance with respect to open embeddings).
For a locally quasi-finite morphism and an open immersion of its source,
sheafification of finite-support covariance gives the canonical map of lower shriek. -/

/- Inclusion of supports defines the presheaf covariance. -/

/- The sheaf map is precisely the sheafification of the presheaf map. -/

variable (V : Y.Etale)

/- The presheaf map sends each formal sum to the same sum on the larger scheme. -/

/- Both covariance maps commute with the canonical descriptions of stalks. -/

variable {X'' : Scheme.{u}} (j' : X'' ⟶ X') [IsOpenImmersion j']

/- Presheaf and sheaf covariance compose for nested open immersions. -/

/- The sheaf covariance is injective. -/

variable [IsSeparated f]

/- In the separated case, covariance agrees with compact-support covariance. -/

end
