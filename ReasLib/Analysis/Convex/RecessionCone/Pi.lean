/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic

/-!
# Recession cones of dependent products

The recession cone of a full dependent product of nonempty sets is the
dependent product of their recession cones. A recession direction is tested
coordinatewise by translating each coordinate by the same nonnegative scalar
multiple of its direction.
-/

public section

/-- The real-ray recession cone of a full dependent product of nonempty sets is the
product of their real-ray recession cones. -/
theorem Set.rayRecessionCone_pi_univ {ι : Type*} {E : ι → Type*}
    [∀ i, Add (E i)] [∀ i, SMul ℝ (E i)]
    (C : ∀ i, Set (E i)) (hCne : ∀ i, (C i).Nonempty) :
    Set.rayRecessionCone ℝ (Set.pi Set.univ C) =
      Set.pi Set.univ (fun i => Set.rayRecessionCone ℝ (C i)) := by
  classical
  choose x₀ hx₀ using hCne
  ext z
  constructor
  · intro hz
    apply Set.mem_pi.mpr
    intro i _ x hx t ht
    let y := Function.update x₀ i x
    have hy : y ∈ Set.pi Set.univ C := by
      apply Set.mem_pi.mpr
      intro j _
      by_cases hji : j = i
      · subst j
        simpa [y] using hx
      · simpa [y, Function.update_of_ne hji] using hx₀ j
    have hyz := Set.mem_pi.mp (hz hy t ht) i (Set.mem_univ i)
    simpa [y] using hyz
  · intro hz x hx t ht
    apply Set.mem_pi.mpr
    intro i hi
    exact (Set.mem_pi.mp hz i hi) (Set.mem_pi.mp hx i hi) t ht
