/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Exactness
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import stacks_project.Chap85.Lemma_85_6_1
public import stacks_project.Chap85.Lemma_85_11_1_Flat

/-!
# Lemma 85.6.3

With assumptions as in Lemma 85.6.1, the functor `g_{n!} : Mod(O_n) ⥤ Mod(O)` is
exact if the structure maps `f_φ⁻¹ O_n ⟶ O_m` are flat for all `φ : n ⟶ m`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

/- Lemma 85.6.3. Module lower shriek from a degree is exact when all outgoing
simplex operators induce flat morphisms of ringed topoi. -/

end CategoryTheory.SimplicialSites

namespace CategoryTheory.Grothendieck

/- Lemma 85.6.3. Module lower shriek from a fiber is exact when all outgoing
simplex operators induce flat morphisms of ringed topoi. -/

end CategoryTheory.Grothendieck
