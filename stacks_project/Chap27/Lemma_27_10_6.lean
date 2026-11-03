/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CompactOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 27.10.6 (1): every quasi-compact open of `Proj(𝒜)` is contained in
`projTwistRatioOpen 𝒜 d` for some positive `d`. -/

/- For a positive `d` and `Y ≤ projTwistRatioOpen 𝒜 d`, every restricted canonical twist of
index `n * d` is invertible. -/

/- For a positive `d` and `Y ≤ projTwistRatioOpen 𝒜 d`, canonical multiplication from the
restricted twists of indices `n * d` and `m` to the twist of index `n * d + m` is an
isomorphism. -/

/- For a graded module, its specified shift comparison restricted to
`Y ≤ projTwistRatioOpen 𝒜 d` is an isomorphism at every index `n * d`. -/

/- If `f` is homogeneous of positive degree `n * d`, the nonvanishing open of its canonical
section on `Y ≤ projTwistRatioOpen 𝒜 d` is `Y.ι ⁻¹ᵁ Proj.basicOpen 𝒜 f`. -/

/- The nonvanishing opens of all global sections of the restricted twists of positive indices
`n * d` form a basis for the topology on `Y`. -/

/- The affine members of the same family of all positive-degree restricted-twist section
nonvanishing opens also form a basis for the topology on `Y`. -/

