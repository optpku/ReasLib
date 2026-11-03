/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap60.Remark_60_6_8_Connection
import StacksCheckRecall

@[expose] public section

universe u v

/- Remark 60.6.8: let `Ω[B⁄A] →ₗ[B] Ω` be a surjective quotient satisfying the
kernel condition of Lemma 10.132.2.  A connection on `M` for the induced
derivation extends by `∇(m ⊗ ω) = ∇(m) ∧ ω + m ⊗ dω`; if its degree-zero curvature
vanishes, these maps square to zero in every degree and form the de Rham complex. -/

