/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Moret-Bailly p-adic tensor square

The tensor square `ℤ_[p] ⊗[ℤ] ℤ_[p]` is not local and its canonical `p`-adic pair is not
henselian.  For odd `p`, Moret-Bailly's explicit idempotent is retained as concrete data, with its
laws separated into proposition-valued declarations.

@stack 0FWU
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct
open IsLocalRing

noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "Aₚ" => ℤ_[p] ⊗[ℤ] ℤ_[p]
local notation "mₚ" => maximalIdeal ℤ_[p]
local notation "pAₚ" => Ideal.map (algebraMap ℤ_[p] Aₚ) mₚ

/-- Moret-Bailly's explicit tensor-square element attached to a square root `u` of `1 + p`.
Under `u ^ 2 = 1 + p`, the displayed `u⁻¹` is the source factor `(1 + p)⁻¹ u`. -/
@[stacks 0FWU "Moret-Bailly tensor-square element"]
def padicInteger_tensor_self_moretBaillyIdempotent [Invertible (2 : ℤ_[p])]
    (u : ℤ_[p]ˣ) : Aₚ :=
  ((⅟(2 : ℤ_[p])) ⊗ₜ[ℤ] (1 : ℤ_[p])) *
    (1 - ((((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ⊗ₜ[ℤ] (u : ℤ_[p]))))

