/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of base for relative pseudo-coherence

The comparison results in this file distinguish an explicit finite-type tower
from the special case supplied by a pseudo-coherent ring map.

@stack 0673
@stack 0DHQ
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace CategoryTheory.DerivedCategory

/- Proof strategy: test both sides on an arbitrary finite polynomial presentation over `R`, then
apply finite restriction of scalars for `m`-pseudo-coherent complexes along `A → B`; use
`Module.Finite A B` and the composite finite-type witness displayed in the statement. -/

/- Proof strategy: unfold relative pseudo-coherence into its family of integer bounds and apply
`isMPseudoCoherentRelativeTo_iff_restrictScalars_of_finite` at every bound. -/

/- Proof strategy: compare finite polynomial presentations over `R` and `A`. The hypothesis `h_A`
controls the change of polynomial base, and transitivity of relative `m`-pseudo-coherence gives
both implications after derived restriction to the common presentation ring. -/

/- Proof strategy: apply the preceding intermediate-base comparison for every integer bound and
reassemble the definition of relative pseudo-coherence. -/

/- Proof strategy: install the displayed composite finite-type structure and apply
`isMPseudoCoherentRelativeTo_iff_of_intermediate_isPseudoCoherentRelativeTo`; only the
definitional pin for `Algebra.FiniteType R B` remains. -/

/- Proof strategy: install the same composite finite-type witness and invoke the unbounded
intermediate-base comparison. -/

/- Proof strategy: obtain relative pseudo-coherence of the target regular module from
`Algebra.targetRegularModule_isPseudoCoherentRelativeTo_of_isPseudoCoherentRingMap`, apply the
intermediate-base comparison with intermediate ring `A`, and identify relative coherence over
`A` with absolute coherence using the self comparison. -/

/- Proof strategy: repeat the preceding argument with the unbounded intermediate-base theorem, or
apply its `m`-version at every bound. -/

/- Proof strategy: use the identity finite polynomial presentation and the derived restriction
functor for `RingHom.id A`; simplify that functor to the identity and unfold the absolute
`m`-pseudo-coherence predicate. -/

/- Proof strategy: apply `isMPseudoCoherentRelativeTo_self_iff` for every integer bound and unfold
the two unbounded pseudo-coherence predicates. -/

end CategoryTheory.DerivedCategory

namespace CategoryTheory.DerivedCategory

end CategoryTheory.DerivedCategory
