/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.ResidueField.FlatExtension
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.5.7: if `R` is a local ring and `K` is a finite field extension of
`ResidueField R`, there exists a flat local map of local rings `R → R'` such that
`maximalIdeal R' = Ideal.map (algebraMap R R') (maximalIdeal R)` and
`ResidueField R' ≃ₐ[ResidueField R] K`. -/

