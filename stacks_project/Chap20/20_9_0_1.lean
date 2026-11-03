/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.Cech.TermIso
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopCat.Presheaf.Cech AlgebraicTopology

universe u v

/- 20.9.0.1: evaluating the ordinary Čech differential of an abelian presheaf at a cochain
and tuple recovers the alternating omitted-index restriction formula. -/

/- The explicit coordinate payload is the signed sum of omitted-index restrictions. -/
#check @TopCat.Presheaf.Cech.differentialToFun

/- The same identification at the morphism level, before evaluating on cochains. -/

end
