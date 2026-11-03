/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Restriction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline

@[expose] public section

universe u

namespace CrystallineModuleSheaf

variable (p : ℕ) [Fact p.Prime] (B : Base.{u} p)

/- Definition 60.11.1: local quasi-coherence means quasi-coherence of the
actual restriction to every thickening in the big crystalline site. -/

/- On the small crystalline site, local quasi-coherence has the same
objectwise meaning. -/

/- A crystal on the big crystalline site has invertible comparison maps
for every morphism. -/

/- The crystal condition on the small crystalline site uses its actual
restriction comparison maps. -/

section BigQuasiCoherence

/- Quasi-coherence on the big site is the canonical Modules on Sites notion. -/

end BigQuasiCoherence

section SmallQuasiCoherence

/- Quasi-coherence on the small site is the same canonical notion. -/

end SmallQuasiCoherence

end CrystallineModuleSheaf

end
