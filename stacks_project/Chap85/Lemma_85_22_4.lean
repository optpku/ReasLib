/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.CartesianDerivedEquivalence

/-!
# Lemma 85.22.4

Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a
sheaf of rings. Let `U` be a hypercovering of `X` in `C`. Let `A ⊂ Mod(O)`
denote the weak Serre subcategory of cartesian `O`-modules. Then the functor
`La^*` defines an equivalence `D⁺(O_X) ≌ D_A⁺(O)` with quasi-inverse `Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite


open SemiRepresentableFamily
  (OverSite     overMap)
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace CategoryTheory.SimplicialObject.Augmented

-- Local instance justification (defeq pin): `Hom.moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `Plus.ι` and `La^*`/`Ra_*` must share that same derived-category instance.

variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.22.4
Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a sheaf of
rings. Let `U` be a hypercovering of `X` in `C`. Let `A ⊂ Mod(O)` denote the weak Serre
subcategory of cartesian `O`-modules. Then the functor `La^*` defines an equivalence
`D⁺(O_X) ≌ D_A⁺(O)` with quasi-inverse `Ra_*`.

Here `U → X` is the augmented simplicial object `A` of the site, `O_X` is the structure
sheaf of `X.localization A.right`, `O` is the structure sheaf of the total ringed site of
the hypercovering `toHypercovering A hA`, `A` is the object property `cartesianProperty`
of cartesian `O`-modules, `La^*` is `plusCartesianFunctor`, and `Ra_*` is
`plusCartesianInverse`. -/

/- The forward functor of `modulePlusCartesianEquivalence` is `La^*` corestricted to
`D_A⁺(O)`. -/

/- The inverse functor of `modulePlusCartesianEquivalence` is `Ra_*` restricted from
`D_A⁺(O)`. -/

end CategoryTheory.SimplicialObject.Augmented
