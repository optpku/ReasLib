/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.RingTheory.LocalRing.ResidueField.ClosedFiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Smooth.Adic.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic Formal Smoothness and the Closed Fiber

@stack 07NQ
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v

