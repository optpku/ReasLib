/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact.Localization
public import StacksCheckRecall.CommandCrossRef

/-!
# Lemma 7.31.3

Localized inverse-image pullback and base-change are category-theoretic
properties of a left-exact adjunction. They are owned by ReasLib and recalled
here in their source-facing specialization to a morphism of topoi.
-/

@[expose] public section

/- Lemma 7.31.3 (04IV): localized inverse image sends a slice object to the
expected pullback object and commutes with further slice pullback in a
commutative localization square. -/

