/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Transition
public import ReasLib.CategoryTheory.InverseSystem.Sequential

@[expose] public section

/-!
# Lower-Truncation Resolution Towers

This leaf owns the algebraic data of a resolution tower over the canonical
lower truncations of a cochain complex.  The tower is represented as an object
of an under category, so its comparison map, cone, and map to its inverse
limit are available uniformly to every downstream construction.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

noncomputable section

universe u v

namespace CochainComplex.LowerTruncation

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- Stacks 070F: the truncation index of the `n`th lower-truncation stage. -/
@[stacks 070F]
abbrev index (n : ℕ) : ℤ := -((n + 1 : ℕ) : ℤ)

/-- Stacks 070F: the `n`th lower truncation of a cochain complex in the canonical sequential
tower. -/
@[stacks 070F]
abbrev stage (K : CochainComplex 𝒜 ℤ) (n : ℕ) : CochainComplex 𝒜 ℤ :=
  K.truncGE (index n)

/-- Stacks 070F: the successor transition in the canonical lower-truncation tower. -/
@[stacks 070F]
noncomputable def step (K : CochainComplex 𝒜 ℤ) (n : ℕ) :
    stage K (n + 1) ⟶ stage K n :=
  truncGEMapOfLE K (a := index (n + 1)) (b := index n)
    (neg_le_neg (Int.ofNat_le_ofNat_of_le (Nat.le_succ (n + 1))))

/-- Stacks 070F: the sequential inverse system of canonical lower truncations of a cochain
complex. -/
@[stacks 070F]
noncomputable def diagram (K : CochainComplex 𝒜 ℤ) :
    SequentialInverseSystem (CochainComplex 𝒜 ℤ) :=
  Functor.ofOpSequence (step K)

/-- Stacks 070F: a lower-truncation resolution tower of `K` with terms in `P`.

Each stage is a termwise-monomorphic, bounded-below, termwise-`P`
quasi-isomorphic model of the corresponding truncation.  Successor maps are
termwise split epimorphisms and have degreewise kernels in `P`. -/
@[stacks 070F]
structure Resolution (P : ObjectProperty 𝒜) (K : CochainComplex 𝒜 ℤ)
    extends Under (diagram K) where
  /-- The comparison at every stage is a bounded-below termwise-`P` quasi-isomorphic
  monomorphism. -/
  isResolutionStage (n : ℕ) :
    _root_.CochainComplex.Plus.TermsIn.Bounded.QuasiIso.Mono P (index n)
      (stage K n) (right.obj (op n)) (hom.app (op n))
  /-- Every successor map is split epic in every cochain degree. -/
  termwiseSplitEpi (n : ℕ) (i : ℤ) : IsSplitEpi ((right.stepMap n).f i)
  /-- The degreewise kernel of every successor map belongs to `P`. -/
  kernel_mem (n : ℕ) (i : ℤ) : P (kernel ((right.stepMap n).f i))

namespace Resolution

variable {P : ObjectProperty 𝒜} {K : CochainComplex 𝒜 ℤ}

/-- The inverse system of resolving complexes underlying a lower-truncation resolution. -/
abbrev tower (S : Resolution P K) :
    SequentialInverseSystem (CochainComplex 𝒜 ℤ) :=
  S.right

/-- The canonical natural transformation from the lower-truncation diagram to the resolving
tower. -/
abbrev comparison (S : Resolution P K) : diagram K ⟶ S.tower :=
  S.hom

/-- The `n`th resolving complex in a lower-truncation resolution. -/
abbrev stage (S : Resolution P K) (n : ℕ) : CochainComplex 𝒜 ℤ :=
  S.tower.obj (op n)

/-- The successor transition of a lower-truncation resolution. -/
abbrev step (S : Resolution P K) (n : ℕ) : S.stage (n + 1) ⟶ S.stage n :=
  S.tower.stepMap n

/-- The comparison map from the source complex to the `n`th resolving complex. -/
@[stacks 070F]
abbrev fromSource (S : Resolution P K) (n : ℕ) : K ⟶ S.stage n :=
  K.πTruncGE (index n) ≫ S.comparison.app (op n)

end Resolution

end CochainComplex.LowerTruncation
