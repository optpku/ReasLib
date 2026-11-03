/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ZariskisMainTheorem
public import ReasLib.RingTheory.NoetherNormalization
public import ReasLib.RingTheory.Ideal.ChineseRemainder
public import ReasLib.RingTheory.Ideal.GoingUp.Finite
import StacksCheckRecall

@[expose] public section

universe u v

open Function
open scoped BigOperators

/- Exercise 111.55.2 (Results) (1): Zariski's Main Theorem. -/

/- Exercise 111.55.2 (Results) (2): Noether normalization. -/

/- Exercise 111.55.2 (Results) (3): Chinese remainder theorem. -/
@[stacks 07DG] #check
  (Ideal.ChineseRemainder.quotientProdEquiv :
    ∀ {R : Type u} {ι : Type v} [CommRing R] [Fintype ι] (ideals : ι → Ideal R),
      Pairwise (IsCoprime on ideals) → (R ⧸ ∏ i, ideals i) ≃+* ∀ i, R ⧸ ideals i)

/- Exercise 111.55.2 (Results) (4): going up for finite ring maps. -/

