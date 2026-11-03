/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.ShortExact
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

/- Lemma 21.17.7 (1): in a short exact sequence of complexes of modules on a ringed site, if the
cokernel complex is termwise flat and the first two complexes are K-flat, then the third is
K-flat. -/

/- Lemma 21.17.7 (2): in a short exact sequence of complexes of modules on a ringed site, if the
cokernel complex is termwise flat and the outer complexes are K-flat, then the middle one is
K-flat. -/

/- Lemma 21.17.7 (3): in a short exact sequence of complexes of modules on a ringed site, if the
cokernel complex is termwise flat and the last two complexes are K-flat, then the first is
K-flat. -/

end SheafOfModules.RingedSite
