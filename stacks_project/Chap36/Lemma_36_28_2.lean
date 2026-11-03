/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.ExtComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalClosed
open RingedSite.Hom
open RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace ProjectionFormula

/- Lemma 36.28.2: for every integer i and quasicoherent module F on S, the canonical
projection-formula comparison identifies degree-i cohomology of
Rf_*(Eᵛ ⊗ᴸ QG) ⊗ᴸ F with degree-i cohomology of
RHom(E, Q(G ⊗ f^*F)), naturally in F. -/

/- The comparison commutes with the connecting maps attached to every short exact
sequence of quasicoherent modules. -/

end ProjectionFormula
end ModuleDerived
end Scheme
end AlgebraicGeometry
