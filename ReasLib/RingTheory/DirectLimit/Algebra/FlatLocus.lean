/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Finite
public import ReasLib.RingTheory.DirectLimit.Algebra.Base
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.Flat.Locus
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descending a flat-locus condition along a directed colimit

This file owns the finite-stage descent of the closed-subset flatness condition for a finitely
presented algebra and module.

@stack 05LM
@stack 05LT
-/

@[expose] public section

noncomputable section

open PrimeSpectrum
open scoped TensorProduct

universe u v w x y

namespace Ring.DirectLimit.FlatLocus

variable {R : Type u} {S : Type v} {M : Type w} {Λ : Type x}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M]
variable [Algebra.FinitePresentation R S] [Module.FinitePresentation S M]
variable [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]

-- Local instance justification (instance diamond): make the direct-limit stage the right scalar
-- ring of each tensor product appearing in the source statement.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A : Λ → Type y) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
variable (φ : ∀ i j, i ≤ j → A i →ₐ[R] A j)
variable [DirectedSystem A fun i j h ↦ (φ i j h : A i →+* A j)]
variable (I : ∀ i, Ideal (A i))

local notation "ρ" => fun i j h ↦ (φ i j h : A i →+* A j)
local notation "A∞" => Ring.DirectLimit A ρ
local notation "ι∞" => Ring.DirectLimit.of A ρ
local notation "I∞" => ⨆ i, Ideal.map (ι∞ i) (I i)
local notation "S∞" => S ⊗[R] A∞
local notation "M∞" => S∞ ⊗[S] M
local notation "S[" i "]" => S ⊗[R] A i
local notation "M[" i "]" => S[i] ⊗[S] M

end Ring.DirectLimit.FlatLocus
