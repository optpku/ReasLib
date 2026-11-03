/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Etale.Weakly.Field

/-!
@stack 092Q
-/

@[expose] public section

open scoped TensorProduct

universe u v

/- Lemma 15.105.16 (092Q) (1): over a field, flat tensor-square multiplication,
weakly etale, and filtered-colimit ind-etale are equivalent.  The shared owner
uses the canonical map-level and `RingHom.IndEtale` forms. -/

/- Lemma 15.105.16 (2): every finitely generated subalgebra of a weakly
etale algebra over a field is etale. -/

#check @Algebra.WeaklyEtale.iff_tensorSquareMul_flat

