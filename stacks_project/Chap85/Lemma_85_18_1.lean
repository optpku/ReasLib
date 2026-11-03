/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.ModuleDescent

/-!
# Lemma 85.18.1

Let `C` be a site with equalizers and fibre products, let `O_C` be a sheaf of rings, and let
`K` be a hypercovering. Then `a^* : Mod(O_C) ⥤ Mod(O)` is fully faithful with essential image
the cartesian `O`-modules, and `a_*` provides the quasi-inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite     overMap)

variable [UnivLE.{max ι u v, w}]

/- Lemma 85.18.1
For a hypercovering of a site with equalizers and pullbacks, augmentation module pullback
is fully faithful with essential image the cartesian modules; its quasi-inverse is
augmentation module pushforward. -/

end RingedSite.Localization.AtSimplicialSR
