/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Subobject.FiniteFree
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.127.2 (0FNR)

@stack 0FNR

The finite-free subcomplex existence theorem is owned by ReasLib on the canonical `Subobject F`
surface.
-/

/- Lemma 15.127.2: a bounded-above free complex contains a finite family of specified elements in
a bounded finite-free subcomplex. -/

#check @HomologicalComplex.IsTermwiseFiniteFree
