/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Specialization
import StacksCheckRecall

/-!
# Lemma 62.4.1

Specialization of associated cycles of a coherent module flat over a discrete
valuation ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
variable (F : X.Modules) [F.IsCoherent] (r : ℕ)

/- Lemma 62.4.1 (1): the generic-fibre support dimension bound implies the
special-fibre support dimension bound. -/

/- Lemma 62.4.1 (2): specialization identifies the generic and special
degree-`r` associated cycles. -/

end AlgebraicGeometry.Scheme.Modules
