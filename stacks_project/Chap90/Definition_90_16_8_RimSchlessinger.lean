/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger

/-!
# Rim-Schlessinger condition (RS)

A category cofibered in groupoids over `C_Λ` satisfies (RS) when every cospan in the
total category lying over a cospan `A₁ → A ← A₂` in `C_Λ` with `A₂ → A` surjective
admits a fibre product whose image is a fibre product in `C_Λ`.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

