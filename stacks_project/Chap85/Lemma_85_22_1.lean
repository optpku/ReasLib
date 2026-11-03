/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.ModuleDescent

/-!
# Lemma 85.22.1

Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a
sheaf of rings. Let `U` be a hypercovering of `X` in `C`. Then
`a^* : Mod(O_X) ⥤ Mod(O)` is fully faithful with essential image the cartesian
`O`-modules, and `a_*` provides the quasi-inverse.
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

variable [UnivLE.{max ι u v, w}]

/- Lemma 85.22.1
Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a sheaf of
rings. Let `U` be a hypercovering of `X` in `C`. With notation as above,
`a^* : Mod(O_X) ⥤ Mod(O)` is fully faithful with essential image the cartesian
`O`-modules. The functor `a_*` provides the quasi-inverse. -/

/- The forward functor of `moduleCartesianEquivalence` is `a^*` corestricted to cartesian
`O`-modules. -/

/- The inverse functor of `moduleCartesianEquivalence` is `a_*` on cartesian `O`-modules. -/

/- An `O`-module on `((C / U)_total, O)` lies in the essential image of `a^*` if and only
if it is cartesian. -/

/- Pullback along the augmentation is fully faithful. -/

end CategoryTheory.SimplicialObject.Augmented
