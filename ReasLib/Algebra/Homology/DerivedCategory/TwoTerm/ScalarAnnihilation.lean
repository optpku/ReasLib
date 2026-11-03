/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar annihilation for two-term derived objects

This file owns the cancellation principle for endomorphisms of two-term derived objects and its
specialization to scalar actions on derived modules.

@stack 0G9I
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.DerivedCategory.TwoTerm

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

local notation "Dᵃ" => _root_.DerivedCategory 𝒜
local notation "H" => _root_.DerivedCategory.homologyFunctor 𝒜

/- Proof strategy: factor `α` and `γ` through the truncation triangles at degrees `-1` and `0`.
The isomorphism on `H⁰` kills the degree-zero component of `γ`, while epimorphy on `H⁻¹` kills
the degree-`-1` component; t-structure orthogonality for the remaining truncation pieces then
forces `γ = 0`. -/

end

section

variable {R : Type u} [CommRing R]

local notation "DMod" => _root_.DerivedCategory (ModuleCat R)
local notation "H" => _root_.DerivedCategory.homologyFunctor (ModuleCat R)

/- Proof strategy: apply `endomorphism_eq_zero_of_comp_eq_zero` to `γ = f • 𝟙 K'`.  Naturality
and bilinearity give `α ≫ γ = f • α = (f • 𝟙 K) ≫ α`, which vanishes by `hf`. -/

end

end CategoryTheory.DerivedCategory.TwoTerm
