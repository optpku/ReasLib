/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
import Mathlib.Tactic.IrreducibleDef

/-!
# Degree-multiplying ring maps and the induced morphisms of `Proj`

A ring homomorphism that multiplies degrees by a fixed integer `e ≥ 1` is not a
`GradedRingHom` unless `e = 1`. The degree-multiplying bundle records that morphism type together with
the open domain and glued scheme morphism it induces on projective spectra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open HomogeneousLocalization

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {e : ℕ}

namespace DegreeMulHom

end DegreeMulHom

namespace PositiveHomogeneous

end PositiveHomogeneous

namespace DegreeMulHom

end DegreeMulHom

end AlgebraicGeometry
