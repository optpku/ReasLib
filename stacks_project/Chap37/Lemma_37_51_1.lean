/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.ProjComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj.RatioOpen
public import stacks_project.Chap37.«37_51_0_1_ProjSpec»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.CanonicalRelativeProjComparison
open AlgebraicGeometry.ProjSpec
open AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.51.1: if `P` is proper over `R` and `L` is an ample invertible
`P.Modules` object, then the canonical comparison from `P` to the relative projective
spectrum of its nonnegative tensor-power section algebra is an isomorphism. -/

/- For every `n : ℤ`, the canonical comparison identifies the projective twist `𝒪(n)`
with the tensor power `L ^⊗ n`. -/

/- The integral and nonnegative tensor-power relative spectra fit into the canonical
two-square Proj–Spec diagram. -/

