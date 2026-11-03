/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.AdicCompletion.Polynomial

/-!
Canonical stage algebra maps and unique compatible lifts identify the polynomial completion
with the inverse limit defining restricted power series. The limit topology is always
complete; no unconditional completeness of the extended-ideal adic topology is asserted.
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A] (r : ℕ) (I : Ideal A) [IsAdicComplete I A]

/- Remark 87.28.2 (1): over an `I`-adically complete ring, canonical stage algebra maps
and unique compatible lifts identify the polynomial completion with restricted power series. -/

/- Remark 87.28.2 (2): the discrete-stage limit topology is always complete, whereas
the extended-ideal adic topology on the polynomial completion need not be. -/

/- Remark 87.28.2 (3): if `I` is finitely generated, restricted power series and the
polynomial completion agree as topological rings, by Algebra, Lemma 10.96.3. -/

