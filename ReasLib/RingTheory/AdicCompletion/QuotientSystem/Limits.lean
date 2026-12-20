/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Positive.Cone
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem

/-!
# Limits of Positive Adic Quotient Systems

The positive quotient tower of a module has the adic completion as its limit.
This leaf packages that universal property and the comparison to the limit of
any positive module inverse system receiving a map from the quotient tower.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace AdicCompletion

variable {R : Type u} [CommRing R]

/-- Extend a cone on the positive adic quotient system by the trivial zeroth
quotient, obtaining the compatible family used by `AdicCompletion.lift`. -/
noncomputable def positiveQuotientConeFamily
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (s : Cone (positiveQuotientSystem I M)) (n : ℕ) :
    s.pt →ₗ[R] M ⧸ I ^ n • (⊤ : Submodule R M) :=
  if hn : 0 < n then
    (PNatInverseSystem.Cone.stageMap s ⟨n, hn⟩).hom
  else
    0

end AdicCompletion
