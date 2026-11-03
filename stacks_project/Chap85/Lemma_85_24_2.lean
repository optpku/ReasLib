/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Simplicial

/-!
# Lemma 85.24.2

In Situation 85.24.1, vanishing of negative self-Exts of each `E_U` produces a cartesian
object of `D(O)` on `((C / u(L))_total, O)` whose restriction to each
`D(O_{C / u(U_{n,i})})` recovers `E_{U_{n,i}}` compatibly, uniquely up to unique
isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open RingedSite.Hom
open RingedSite.ModuleDerived
open RingedSite.Localization.AtSimplicialSR
open RingedSite.Localization.AtSimplicialSR.ModuleDerived
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w uB vB

open SemiRepresentableFamily
  (OverSite     overMap)

namespace RingedSite.ModuleDerived.LocallyGiven

variable {h_univLE_carrier : UnivLE.{max u v, w}}
variable {B : Type uB} [Category.{vB} B]

variable (L : SimplicialObject (FormalCoproduct.{ι} B))
variable [h_univLE_index : UnivLE.{max ι u v, w}]

/- Lemma 85.24.2 (1). A cartesian realization with compatible component identifications exists. -/

/- Lemma 85.24.2 (2). The isomorphism compatible with the chosen identifications is unique. -/

end RingedSite.ModuleDerived.LocallyGiven
