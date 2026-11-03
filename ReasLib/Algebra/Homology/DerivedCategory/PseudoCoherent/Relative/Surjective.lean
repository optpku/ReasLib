/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.ChangeOfBase
public import ReasLib.RingTheory.RingHom.Perfect.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative pseudo-coherence across a surjection

For a surjective map, relative pseudo-coherence over the source is the absolute
pseudo-coherence of the restricted derived object.  Combined with flat finite-presentation
hypotheses over a common base, this gives the five equivalent forms used in change of rings.

@stack 0E1T
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory

/- Proof strategy: use the zero-variable presentation of `A` supplied by the surjection and the
displayed finite-type instance; identify restriction along that presentation with
`ModuleCat.derivedRestrictionOfScalars (algebraMap B A)`. -/

/- Proof strategy: apply the surjective `m`-pseudo-coherence criterion at every integer bound and
unfold relative and absolute pseudo-coherence. -/

/- Proof strategy: prove the five-cycle with `List.TFAE.out`. Use the perfect, hence
pseudo-coherent, instances for the flat finitely presented maps `R → B` and `R → A`; combine the
relative/absolute comparison, intermediate-base change, and the surjective restriction criterion. -/

/- Proof strategy: follow the same `List.TFAE` cycle as the pseudo-coherent case, using the
`m`-versions of relative/absolute comparison, change of intermediate base, and surjective derived
restriction. -/

end CategoryTheory.DerivedCategory
