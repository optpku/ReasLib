/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Positive.Cone
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem.Limits

/-!
# Adic Completion and Positive Inverse Systems

This leaf owns the comparison between an adic completion and the limit of a
positive inverse system.  It is organized around a compatible cone, so a
family of stage maps and its naturality are represented once by the standard
categorical object rather than repeated as separate hypotheses.

@stack 0G1Q
@stack 09B8
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u v

namespace CategoryTheory.PNatInverseSystem.Cone

variable {R : Type u} [CommRing R]
variable {F : PNatInverseSystem (ModuleCat.{v} R)}

/-- The map from the quotient of a cone vertex by `I ^ n` to the `n`th stage,
obtained by descending the cone stage map. -/
abbrev adicQuotientStageMap
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    (n : ℕ+) :
    (s.pt ⧸ I ^ (n : ℕ) • (⊤ : Submodule R s.pt)) →ₗ[R] F.stage n :=
  (I ^ (n : ℕ) • (⊤ : Submodule R s.pt)).liftQ
    (PNatInverseSystem.Cone.stageMap s n).hom (h_ker n)

end CategoryTheory.PNatInverseSystem.Cone

namespace CategoryTheory.PNatInverseSystem

variable {R : Type u} [CommRing R]

/-- The map from the `I ^ n` quotient of an inverse limit to its `n`th stage,
obtained by descending the canonical limit projection. -/
abbrev limitProjectionQuotient
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n))
    (n : ℕ+) :
    ((limit F : ModuleCat R) ⧸
        I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R))) →ₗ[R] F.stage n :=
  (I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R))).liftQ
    (F.limitProjectionLinearMap n) (h_ker n)

end CategoryTheory.PNatInverseSystem
