/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.RelativeExtRepresentability

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula

/- Remark 36.35.12 (1): under the hypotheses of Lemma 36.35.11, the relative Ext
functor of `K` against `E ⊗ Lf^*(-)` has a pseudo-coherent representative on `S`. -/

/- Remark 36.35.12 (2): any two pseudo-coherent representatives of the relative Ext
functor furnished by Lemma 36.35.11 are isomorphic in the derived category of `S`. -/

end AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
