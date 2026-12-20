/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional real Euclidean vectors

This module defines the real Euclidean vector space indexed by `Fin d` and the
coercion that sends a real coordinate function to its corresponding vector.
-/

namespace RLTheory

variable {d : ℕ}

/-- The real Euclidean space with coordinates indexed by `Fin d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Regard a real coordinate function on `Fin d` as a Euclidean vector with the same coordinates. -/
instance : Coe (Fin d → ℝ) (E d) := ⟨WithLp.toLp 2⟩

end RLTheory
