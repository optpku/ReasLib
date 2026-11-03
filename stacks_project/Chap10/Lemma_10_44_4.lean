/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.PurelyInseparable
import StacksCheckRecall

@[expose] public section

/-!
# Geometric reducedness tests

Lemma 10.44.4 (Tag 030V) is retained as a source-facing recall block.  Its five-way TFAE
packaging is not an appropriate shared owner: the reusable API is split into the finite purely
inseparable criterion, the first Frobenius-root criterion, the perfect-closure criterion, and
mathlib's algebraic-closure characterization.

@stack 030V
-/

/- Lemma 10.44.4 (Tag 030V), finite purely inseparable extensions. -/

/- Lemma 10.44.4 (Tag 030V), the first Frobenius-root test. -/

/- Lemma 10.44.4 (Tag 030V), the relative perfect-closure test. -/

/- Lemma 10.44.4 (Tag 030V), the algebraic-closure test from mathlib. -/
@[stacks 030V]
#check @Algebra.isGeometricallyReduced_field_iff
