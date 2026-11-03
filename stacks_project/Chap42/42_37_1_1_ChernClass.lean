/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.ChernClass

@[expose] public section

open CategoryTheory
open scoped BigOperators

universe u

namespace AlgebraicGeometry.ChowGroup

variable {S X P : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]
variable [IsIntegral X] (E : X.Modules) (r : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable (π : P ⟶ X) 
variable [LocallyOfFiniteType (π ≫ p)] (n : ℤ)
variable (hn : p.relativeDimensionFunction δ (genericPoint X) = n)

/- The shared projective-bundle formula has the expected degree-specific data type. -/

/- The shared constructor rebuilds a projective-bundle formula from its observable data. -/

/- Rebuilding a formula from its fields recovers that formula. -/

/- The shared construction returns the finite normalized Chern family. -/

/- The zeroth member of the shared Chern family is the fundamental Chow class. -/

/- The abstract formula construction satisfies its signed relation. -/

end AlgebraicGeometry.ChowGroup

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle

variable {S X P : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]
variable [IsIntegral X] (E : X.Modules) (r : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable (π : P ⟶ X) 
variable (n : ℤ) (hn : p.relativeDimensionFunction δ (genericPoint X) = n)

/- The shared geometric term has the expected degree-indexed additive-map type. -/

/- The positive geometric Chern map is bijective. -/

/- A represented finite-rank projective bundle has normalized Chern classes satisfying the
signed geometric relation. -/

end AlgebraicGeometry.ChowGroup.ProjectiveBundle
