/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange.Perfect

/-!
# Open immersions and upper shriek base change

This module re-exports the theory of open immersions of schemes together with the
algebraic setup for upper shriek base change. The latter includes extension of
coefficients in polynomial presentations and the Tor-independence results for flat maps.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory
namespace ModuleCat
namespace UpperShriek
namespace Presentation

variable {R R' : Type u} [CommRing R] [CommRing R']

end Presentation
end UpperShriek
end ModuleCat
end CategoryTheory
