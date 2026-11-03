/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.Cohomology.BrauerVanishing
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action.ModuleCat

/- Proposition 59.67.4 (1): if `Br(K')` is trivial for every finite extension `K'` of a field
`K` with separable algebraic closure `Ksep`, then the continuous cohomology
`DiscreteModuleCat.continuousCohomology (Gal(Ksep/K)) (unitsModule K Ksep) q` vanishes for
every `q ≥ 1`. -/

/- Proposition 59.67.4 (2): if `Br(K')` is trivial for every finite extension `K'` of a field
`K` with separable algebraic closure `Ksep`, then for every torsion discrete
`Gal(Ksep/K)`-module `M` the continuous cohomology
`DiscreteModuleCat.continuousCohomology (Gal(Ksep/K)) M q` vanishes for every `q ≥ 2`. -/

end
