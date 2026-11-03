/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.LocallyQuasiFinite.Composition
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
variable [LocallyQuasiFinite f] [LocallyQuasiFinite g]
variable [LocallyOfFiniteType f] [LocallyOfFiniteType g]
variable [IsSeparated f] [IsSeparated g]
variable [HasCoproducts.{u} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/- Lemma 63.6.3. For separated locally quasi-finite morphisms `f` and `g`,
there is a canonical isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!`. -/

variable {T : Scheme.{u}} (h : Z ⟶ T)
variable [LocallyQuasiFinite h] [LocallyOfFiniteType h]
variable [HasCoproducts.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]

/- Lemma 63.6.3. For a third locally quasi-finite morphism `h`, the
associativity square of the canonical composition identifications commutes. -/

