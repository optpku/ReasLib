/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.UnboundedDescent

/-!
# Lemma 85.23.3

Let `(C, O_C)` be a ringed site. Assume given weak Serre subcategories `A_U ⊂ Mod(O_U)`
satisfying conditions (1), (2), and (3). Assume `C` has equalizers and fibre products and
let `K` be a hypercovering. Let `((C / K)_total, O)` be as in Remark 85.16.5. Let
`A_total ⊂ Mod(O)` denote the weak Serre subcategory of cartesian `O`-modules `F` whose
restriction `F_n` is in `A_{K_n}` for all `n`. Then the functor `La^*` defines an
equivalence `D_A(O_C) ≌ D_{A_total}(O)` with quasi-inverse `Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open RingedSite.FiberwiseSerre
open RingedSite.Hom
open RingedSite.Localization
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι wι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite     overMap)

-- Local instance justification (defeq pin): `Hom.moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; cohomologyIn FullSubcategory and `toAmbient.modulePullbackDerived`/`modulePushforwardDerived` must share that same derived-category instance.

variable [UnivLE.{max u v, w}]

variable [UnivLE.{max ι u v, w}]

/- Lemma 85.23.3. For a terminal hypercovering and a local restriction-stable weak Serre
family with fiberwise bounded cohomology, canonical `La^*` is an equivalence. The restricted
canonical adjunction below identifies `Ra_*` as its quasi-inverse. -/

end RingedSite.Localization.AtSimplicialSR

end
