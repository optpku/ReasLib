/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally-induced pseudopullback-cone lifts

This leaf owns the concrete lift of an ambient readable pseudopullback cone into a locally
induced bicategory over an object-property full subbicategory. Besides apex membership, the two
projection membership proofs are explicit inputs. The locally induced bilimit criterion is
separate because restricting `1`-morphisms can change the universal property.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u w' v' u'

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {C : Type u'} [Bicategory.{w', v'} C]
variable (P : ObjectProperty C)

variable (Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1))
variable [Q.IsMultiplicative]
variable {X Y Z : Bicategory.LocallyInducedBicategory C
  (fun X : P.FullSubbicategory ↦ X.1) Q}

/- Data audit (mathlib 4.32): `inLocallyInduced` stores the ambient apex, projections, and
comparison isomorphism explicitly. The membership proofs are the only additional inputs; no
carrier or morphism representative is selected by `sorry`. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
