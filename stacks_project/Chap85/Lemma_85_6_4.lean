/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Injective

/-!
# Lemma 85.6.4

In Situation 85.3.3, restriction to degree `n` preserves injective module
sheaves when the maps `f_φ⁻¹ O_n ⟶ O_m` are flat for every `φ : n ⟶ m`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite

universe u v w

namespace CategoryTheory.SimplicialSites

/- Lemma 85.6.4. In the continuous-site presentation, restriction to a fixed
degree preserves injective module sheaves under outgoing flatness. -/

end CategoryTheory.SimplicialSites

namespace CategoryTheory.Grothendieck

/- Lemma 85.6.4. In the cocontinuous fiber presentation, restriction to a fixed
degree preserves injective module sheaves under outgoing flatness. -/

end CategoryTheory.Grothendieck
