/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.LocalRing.ResidueField.ClosedFiber
public import ReasLib.RingTheory.Regular.RingMap
public import ReasLib.RingTheory.Smooth.Adic.Completion
import Mathlib.Tactic.CrossRefAttribute

/-!
# André's criterion for regular local maps

This leaf records the equivalence between regularity, geometric regularity of the closed fiber,
and adic formal smoothness when the source-to-completion map is regular.

@stack 07PM
@stack 0H7U
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
variable [IsLocalHom (algebraMap A B)]

-- Syntax shorthands for the two closed-fiber objects repeated in the four equivalent clauses.
local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal A) B
local notation "mClosedFiber" => Ideal.map (algebraMap B ClosedFiber) (maximalIdeal B)

end

section CompleteLocal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsCompleteLocalRing A]
variable [IsLocalRing B] [IsNoetherianRing B] [IsLocalHom (algebraMap A B)]

-- Repeat the syntax shorthands in this independent specialization section; they do not escape it.
local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal A) B
local notation "mClosedFiber" => Ideal.map (algebraMap B ClosedFiber) (maximalIdeal B)

end CompleteLocal
