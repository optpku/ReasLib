/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence.Kunneth
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.64.4 (Künneth Spectral Sequence)

@stack 0H7Z
-/

/- Lemma 15.64.4 (Künneth Spectral Sequence) (`0H7Z`): the bounded Künneth spectral sequence,
its Tor page-two terms, boundedness, and derived-tensor abutment are owned by ReasLib. -/

#check @CategoryTheory.kunnethDerivedTensorPageTwo

