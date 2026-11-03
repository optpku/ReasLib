/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative Tor amplitude and flat models

Tor amplitude along a ring map is Tor amplitude after derived restriction of scalars.  The
algebra-specialized model theorem separates the flatness assumption on the ring map from the
intrinsic predicates.

The current derived restriction-of-scalars owner uses universe-aligned `ModuleCat` categories,
so this derived predicate layer shares `u`.  The underlying module-level `FlatAlong` and raw
complex leaves are independent-universe APIs; this boundary is intentional rather than a
source-specific restriction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A]

/- Proof strategy: unfold the relative abbreviations and apply the absolute
`hasFiniteTorDimension_iff` theorem to the derived restriction of scalars of `K`. -/

/- Proof strategy: specialize `hasFiniteTorDimensionAlong_iff` to `algebraMap R A` and unfold
the `Over` abbreviations. -/

/- Proof strategy: the absolute lower Tor bound makes the restricted object `IsGE a`; reflect
the resulting homology vanishing through the exact faithful restriction-of-scalars functor. -/

/- Proof strategy: the absolute upper Tor bound makes the restricted object `IsLE b`; reflect
the resulting homology vanishing through the exact faithful restriction-of-scalars functor. -/

/- Proof strategy: specialize `HasTorAmplitudeGEAlong.isGE` to `algebraMap R A`. -/

/- Proof strategy: specialize `HasTorAmplitudeLEAlong.isLE` to `algebraMap R A`. -/

end CategoryTheory.DerivedCategory
