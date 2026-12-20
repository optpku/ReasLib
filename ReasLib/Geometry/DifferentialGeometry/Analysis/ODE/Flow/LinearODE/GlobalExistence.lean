/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution


noncomputable section

open Set

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

section GlobalExistence

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_linearODE_solution_of_short_at
    {A : ℝ → (G →L[ℝ] G)} {c T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn A (Icc (c - T) (c + T)))
    (hA_bd : ∀ t ∈ Icc (c - T) (c + T), ‖A t‖ ≤ M)
    (Y_c : G) :
    ∃ Z : ℝ → G, Z c = Y_c ∧
      ∀ t ∈ Icc (c - T) (c + T), HasDerivWithinAt Z (A t (Z t))
        (Icc (c - T) (c + T)) t :=
  exists_linearODE_solution_of_short (A := A) (h₀ := c) (T := T) (M := M)
    hT hM hMT hA_cont hA_bd Y_c

theorem hasLinearODESolution_of_continuousOn
    {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b)
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    {x : F} (hx : x ∈ U) :
    HasLinearODESolution A a b h₀ Z₀ x := by
  exact _root_.ODE.exists_linear_on_open isOpen_Ioo isPreconnected_Ioo
    (ContinuousOn.uncurry_left (a := x) (sα := U) (sβ := Ioo a b) hx hA_cont) h₀_mem (Z₀ x)

theorem linearODESolution_hasDerivAt
    {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b)
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (linearODESolution A a b h₀ Z₀ x ·)
      (A x t (linearODESolution A a b h₀ Z₀ x t)) t :=
  linearODESolution_hasDerivAt_of_hasSolution A a b h₀ Z₀
    (hasLinearODESolution_of_continuousOn h₀_mem hA_cont hx) ht

end GlobalExistence

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
