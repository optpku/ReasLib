/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import ReasLib.RingTheory.Extension.Cotangent.KernelComparison
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 90.3.11 (1): there is a canonical map
`(ker (algebraMap Λ k)).Cotangent ⟶ H1Cotangent Λ k` from
`m_Λ / m_Λ²` to `H¹(L_{k/Λ})`. -/

/- Lemma 90.3.11 (2): if `k' ⊆ k` is separable, then the induced base-change map is bijective. -/

/- Lemma 90.3.11 (3): if `k = k'`, then the canonical comparison agrees pointwise with
the kernel-cotangent equivalence. -/

/- Lemma 90.3.11 (4): for a surjective `Λ`-algebra map `A → k`, the composite comparison
is induced by the inclusion of kernels. -/

