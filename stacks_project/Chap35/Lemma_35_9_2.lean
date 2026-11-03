/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cech.Amitsur
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite.Cech

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/- Lemma 35.9.2 (1): for a standard affine cover in any of the five big standard
topologies, restriction from the covered affine scheme to the coproduct is faithfully flat. -/

/- Lemma 35.9.2 (2): the Čech complex of a standard affine cover on any big standard
site is isomorphic to the Amitsur complex of its coproduct sections map. -/

/- Lemma 35.9.2 (3): positive Čech cohomology of an associated quasi-coherent module
vanishes for a standard affine cover on any big standard site. -/

/- Lemma 35.9.2 (4): for a standard affine cover on the small Zariski or étale site,
restriction from the covered affine scheme to the coproduct is faithfully flat. -/

/- Lemma 35.9.2 (5): the Čech complex of a standard affine cover on the small Zariski
or étale site is isomorphic to the Amitsur complex of its coproduct sections map. -/

/- Lemma 35.9.2 (6): positive Čech cohomology of an associated quasi-coherent module
vanishes for a standard affine cover on the small Zariski or étale site. -/

end AlgebraicGeometry.Scheme.AssociatedModule
