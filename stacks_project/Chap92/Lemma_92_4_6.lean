/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.LowerShriek
import StacksCheckRecall

/-!
# Underived lower shriek on a polynomial algebra

Lemma 92.4.6 records that if `B` is a polynomial `A`-algebra, then the underived
lower shriek `π_!` of `π` from 92.4.0.1 is exact and evaluates a presheaf at the
identity object `B ⟶ B`. The source proof applies Lemma 92.4.1 to the constant
simplicial algebra on `B`; equivalently, `B ⟶ B` is terminal in `PolynomialOver`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
universe u v w

/- Lemma 92.4.6. For a polynomial `A`-algebra `B`, underived lower shriek is exact. -/

