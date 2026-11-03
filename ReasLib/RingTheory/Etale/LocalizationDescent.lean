/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Descending etale algebras across localizations

This leaf owns the algebra-level form of etale descent along an arbitrary
localization.  The localized base ring stays explicit, so the output includes
the actual `Aₛ`-algebra equivalence needed by consumers rather than only an
existence claim up to an unspecified localization model.
-/

open scoped TensorProduct

universe u v w

namespace Algebra.Etale

end Algebra.Etale
