/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.29.7 (1): a coproduct of quasi-coherent modules on an algebraic space is
quasi-coherent. -/

/- Lemma 66.29.7 (2): quasi-coherent modules on an algebraic space are closed under
colimits of every universe-compatible shape. -/

/- Lemma 66.29.7 (3): the kernel and cokernel of a morphism of quasi-coherent modules on
an algebraic space are quasi-coherent. -/

/- Lemma 66.29.7 (4): in a short exact sequence of modules on an algebraic space, if two
of the three terms are quasi-coherent then so is the third. -/

/- Lemma 66.29.7 (5): the tensor product of two quasi-coherent modules on an algebraic
space is quasi-coherent. -/

/- Lemma 66.29.7 (6): internal Hom from a finitely presented module to a quasi-coherent
module on an algebraic space is quasi-coherent. -/

end AlgebraicGeometry.AlgebraicSpace
