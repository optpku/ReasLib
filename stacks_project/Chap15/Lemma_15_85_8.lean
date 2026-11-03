/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ScalarAnnihilation
import StacksCheckRecall

/-!
# Scalar annihilation for two-term complexes

Lemma 15.85.8 transfers the vanishing of a scalar action across a morphism that is an
isomorphism on `H⁰` and an epimorphism on `H⁻¹`.

@stack 0G9I
-/

@[expose] public section

open CategoryTheory

universe w v u

/- Lemma 15.85.8 (0G9I): for two-term objects `K` and `K'`, a scalar annihilating `K` also
annihilates `K'` under the stated homology hypotheses. -/

