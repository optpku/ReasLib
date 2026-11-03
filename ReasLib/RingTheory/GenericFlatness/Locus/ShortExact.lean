/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.FinitePresentation.Exact
public import ReasLib.RingTheory.GenericFlatness.Localization.Away
public import ReasLib.RingTheory.GenericFlatness.Locus

/-!
# Generic-flatness loci in short exact sequences

The condition-level closure statement and the induced locus inclusion are kept
separate, so applications can use either layer without replaying the basic-open
refinement argument.
-/

@[expose] public section

universe u v

namespace GenericFlatness

/- API design for 051W: the condition-level theorem is the algebraic closure rule and the
locus inclusion is its topological consumer.  Keeping both avoids forcing downstream proofs to
unpack the union-of-basic-opens definition when they already have a fixed localization witness. -/

namespace LocalizationCondition

end LocalizationCondition

namespace ShortExact

end ShortExact
end GenericFlatness
