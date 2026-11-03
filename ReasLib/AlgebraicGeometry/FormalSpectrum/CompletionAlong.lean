/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.AlgebraicSpaceComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison from Spec to Spf for completions along a closed subset

A morphism `g : Spec(R) ⟶ X` over `S` with inverse image of `T` equal to the
closed point of `Spec(R)`, with `R` carrying its maximal-adic topology, induces
a morphism `Spf(R) ⟶ completionAlong X T` by the colimit of the sheafified
affine stages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace
