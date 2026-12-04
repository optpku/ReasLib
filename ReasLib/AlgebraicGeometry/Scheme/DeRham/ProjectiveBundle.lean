/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.Realization
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LerayHirsch.Absolute

/-!
# First Chern class degrees for the projective bundle formula

The powers of the first Chern class of the tautological quotient line bundle
act in even cohomological degrees. The function `chernMapDegree` records the
degree `2i` of the `i`-fold action using the recursive degree convention for
shifted endomorphisms. The imports supply projective bundle models and the
de Rham Leray–Hirsch setting.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open scoped MonoidalCategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle

variable {S X P : Scheme.{u}}

-- Local instance justification (defeq pin): the formula uses the named canonical coefficient pushforward model, not a caller-supplied derived-functor choice.

/-- The recursively accumulated integer degree of an iterated first-Chern action. -/
def chernMapDegree : ℕ → ℤ := CanonicalAction.evenDegree

-- Local instance justification (defeq pin): pushed first-Chern actions use the specified total-derived coefficient pushforward shift.

end AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle
