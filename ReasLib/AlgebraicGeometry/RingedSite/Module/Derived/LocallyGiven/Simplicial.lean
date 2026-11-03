/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.CategoryTheory.Sites.Sigma
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family.Derived

/-!
# Compatible restrictions of a locally given derived datum along a simplicial SR object

Given a locally given datum `D` and a simplicial object `L` of `SR(B)`, a cartesian object
`E` of `D(O)` on `((C / u(L))_total, O)` is a compatible restriction of `D` when its
two-step restriction to each slice `D(O_{C / u(U_{n,i})})` recovers `E_{U_{n,i}}` via
isomorphisms compatible with the maps `ρ_a`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Sheaf.InternalModule (underlyingApp)
open RingedSite
open RingedSite.Hom
open RingedSite.ModuleDerived
open RingedSite.Localization.AtSimplicialSR
open RingedSite.Localization.AtSimplicialSR.ModuleDerived
open RingedSite.Localization.AtSR
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w uB vB

namespace RingedSite.ModuleDerived.LocallyGiven

open SemiRepresentableFamily
  (OverSite     overMap
    overIncl overMap_comp_incl forget_comp_incl )

variable {B : Type uB} [Category.{vB} B]

section CarrierUnivLE

variable [h_univLE_carrier : UnivLE.{max u v, w}]

end CarrierUnivLE

section SliceCore

variable [h_le : UnivLE.{max u v, w}]

end SliceCore

variable {h_univLE_carrier : UnivLE.{max u v, w}}

section Data

variable (L : SimplicialObject (FormalCoproduct.{ι} B))
variable [h_univLE_index : UnivLE.{max ι u v, w}]

end Data

section OfGlobal

variable [h_univLE_index : UnivLE.{max ι u v, w}]

end OfGlobal

variable {h_univLE_carrier : UnivLE.{max u v, w}}
variable {B : Type uB} [Category.{vB} B]

variable (L : SimplicialObject (FormalCoproduct.{ι} B))
variable [h_univLE_index : UnivLE.{max ι u v, w}]

end RingedSite.ModuleDerived.LocallyGiven
