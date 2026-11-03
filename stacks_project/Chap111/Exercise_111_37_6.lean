/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.DegreeMul
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.DegreeMulExamples
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Veronese
import StacksCheckRecall

/-!
# Exercise 111.37.6: maps of `Proj`

A ring map `ψ : R → S` of `ℕ`-graded rings with `ψ(R_d) ⊆ S_{d e}` for `e ≥ 1`
induces a scheme morphism from the open `U = ⋃ D₊(ψ(f)) ⊆ Proj S` to `Proj R`.
-/

@[expose] public section

open CategoryTheory

universe u

/- Exercise 111.37.6 (1): the admissibility open consists of points for which some
positive homogeneous element maps outside the homogeneous prime ideal. -/

/- Exercise 111.37.6 (2): the coordinate inclusion from `ℤ[X]` into `ℤ[X,Y]`
has a proper admissibility open. -/

/- Exercise 111.37.6 (3): the identity of standard-graded `ℤ[X,Y]` has full domain. -/

/- Exercise 111.37.6 (4): the canonical continuous map comes with its sheaf map,
constructed by gluing the prescribed homogeneous-localization morphisms. -/

/- Exercise 111.37.6 (5): every positive Veronese inclusion has full domain,
and its constructed morphism of projective spectra is an isomorphism. -/

