/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity.Local
public import ReasLib.RingTheory.Smooth.Adic.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometric Regularity and Adic Formal Smoothness

@stack 07EL
-/

@[expose] public section

noncomputable section

open Algebra IsLocalRing IntermediateField
open scoped TensorProduct

universe u v

