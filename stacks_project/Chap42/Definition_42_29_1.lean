/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowGroup.Gysin

open CategoryTheory Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
  (ℒ : X.Modules)  (s : ℒ.sections) (k : ℤ)

/- Definition 42.29.1: the Gysin homomorphism from degree-`k + 1` cycles on `X` to
degree-`k` Chow classes on the zero scheme of `s`. -/

/- On an integral generator not contained in the zero scheme, Gysin intersection is the
cycle of the scheme-theoretic intersection. -/

/- On an integral generator contained in the zero scheme, Gysin intersection is the
pushforward of first-Chern intersection on that generator. -/

/- The Gysin map extends the two generator rules by a locally finite linear sum. -/

section Cartier

/- Effective-Cartier intersection is proper pushforward of the Gysin class along the
zero-scheme immersion. -/

end Cartier

end AlgebraicGeometry.Scheme.Modules
