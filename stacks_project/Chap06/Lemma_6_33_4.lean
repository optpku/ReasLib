/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.OpenCover.Algebraic.Basis
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenCover
import StacksCheckRecall

@[expose] public section

/- Lemma 6.33.4 (1): for an open cover `X = ⋃ i, U i`, restriction gives an equivalence between
sheaves of sets on `X` and open-cover gluing data for `U`. This is the set-valued specialization
of the coefficient-generic algebraic descent equivalence. -/

/- Lemma 6.33.4 (2): for an open cover `X = ⋃ i, U i`, restriction gives an equivalence between
sheaves of abelian groups on `X` and their open-cover gluing data. -/

/- Lemma 6.33.4 (3): for a type of algebraic structures, restriction gives an equivalence
between `C`-valued sheaves on `X` and their open-cover gluing data. -/

/- Lemma 6.33.4 (4): under the Stacks convention that rings are commutative with `1`,
restriction gives an equivalence between sheaves of modules on `X` and their open-cover gluing
data. The library owner is stated for arbitrary ring sheaves, so the commutative source statement
is its direct specialization. -/

