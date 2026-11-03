/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Locality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe v

set_option allowUnsafeReducibility true in
-- Local declaration justification (localized automation): unfolding the open-subscheme coercion exposes the canonical Noetherian restriction instance to typeclass search.
attribute [local reducible] Scheme.Opens.toScheme

/- Lemma 48.30.10: let `j : U ⟶ X` be an open immersion of Noetherian schemes and
`K` a positive inverse system in `Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]`. For a
finite open cover `W` of `X`, the pro-object presented by `K` is isomorphic to that of a
Deligne system for `j` if and only if this holds after restriction to every `W i`, with
respect to the restricted open immersion `j ∣_ W i`. -/

