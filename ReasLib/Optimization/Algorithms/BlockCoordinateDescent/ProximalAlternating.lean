/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.Proximal.LinearizedModel
public import ReasLib.Optimization.Proximal.WithTop.GradientStep

/-!
# Proximal alternating linearized sweeps

A sweep minimizes each block cost plus the linearized coupling and a
positive quadratic penalty on displacement. The first subproblem fixes the
old second block, and the second subproblem uses the updated first block.

The two model minimizations are equivalent to successive forward–backward
proximal steps. A zero-dimensional second block with zero penalty reduces
the sweep to the first block's linearized proximal model.
-/

public section

namespace PALM

variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
  (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (c d : ℝ)

/-- The legal successors of `s` under one alternating proximal linearization sweep.
Both coefficients must be positive, and the second model uses the newly chosen first block. -/
@[expose] noncomputable def linearizedSweep
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {t |
    (0 < c ∧ IsMinOn (proximal_linearized_model f s.1 (gradient (fun a ↦ H (a, s.2)) s.1) c)
      Set.univ t.1) ∧
    (0 < d ∧ IsMinOn (proximal_linearized_model g s.2 (gradient (fun b ↦ H (t.1, b)) s.2) d)
      Set.univ t.2)}

/-- A pair `t` is a legal successor of `s` exactly when both coefficients are positive
and both blocks globally minimize their respective linearized quadratic models.
The first model fixes `s.2`, and the second fixes `t.1`. -/
theorem mem_linearizedSweep_iff (s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    t ∈ linearizedSweep f g H c d s ↔
      let modelX (x : EuclideanSpace ℝ (Fin n)) := f x + WithTop.some
        (inner ℝ (x - s.1) (gradient (fun a ↦ H (a, s.2)) s.1) + (c / 2) * ‖x - s.1‖ ^ 2)
      let modelY (y : EuclideanSpace ℝ (Fin m)) := g y + WithTop.some
        (inner ℝ (y - s.2) (gradient (fun b ↦ H (t.1, b)) s.2) + (d / 2) * ‖y - s.2‖ ^ 2)
      (0 < c ∧ IsMinOn modelX Set.univ t.1) ∧ (0 < d ∧ IsMinOn modelY Set.univ t.2) :=
  Iff.rfl

/-- With positive coefficients `c` and `d`, a pair `t` is a legal successor of `s`
exactly when its two blocks globally minimize their respective quadratic models in order.
The first model fixes the old second block `s.2`, and the second fixes the updated
first block `t.1`. -/
theorem mem_linearizedSweep_iff_of_pos
    (s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (hc : 0 < c) (hd : 0 < d) :
    t ∈ linearizedSweep f g H c d s ↔
      let modelX (x : EuclideanSpace ℝ (Fin n)) := f x + WithTop.some
        (inner ℝ (x - s.1) (gradient (fun a ↦ H (a, s.2)) s.1) + (c / 2) * ‖x - s.1‖ ^ 2)
      let modelY (y : EuclideanSpace ℝ (Fin m)) := g y + WithTop.some
        (inner ℝ (y - s.2) (gradient (fun b ↦ H (t.1, b)) s.2) + (d / 2) * ‖y - s.2‖ ^ 2)
      IsMinOn modelX Set.univ t.1 ∧ IsMinOn modelY Set.univ t.2 := by
  -- Expose the successor predicate and discharge both positivity guards.
  simp only [PALM.mem_linearizedSweep_iff, hc, hd, true_and]

/-- Every point of a subsingleton minimizes any objective on any comparison set. -/
private lemma isMinOnOfSubsingleton {α β : Type*} [Subsingleton α] [Preorder β]
    (q : α → β) (s : Set α) (a : α) : IsMinOn q s a := by
  -- Every comparison point is the proposed minimizer itself.
  rw [isMinOn_iff]
  intro b _
  rw [Subsingleton.elim b a]

/-- With positive coefficients and a subsingleton second block, a pair is a legal
PALM successor exactly when its first block globally minimizes the first model. -/
private lemma mem_linearizedSweep_iff_of_subsingleton {n m : ℕ}
    [hSub : Subsingleton (EuclideanSpace ℝ (Fin m))]
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (s p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    p ∈ PALM.linearizedSweep f g H c d s ↔
      IsMinOn (fun z ↦ f z + WithTop.some
        (inner ℝ (z - s.1) (gradient (fun a ↦ H (a, s.2)) s.1) +
          (c / 2) * ‖z - s.1‖ ^ 2)) Set.univ p.1 := by
  -- Positivity leaves the two minimization conditions. The second is automatic.
  rw [PALM.mem_linearizedSweep_iff_of_pos f g H c d s p hc hd]
  exact and_iff_left (isMinOnOfSubsingleton _ _ _)

/-- For a zero-dimensional second block with zero penalty, a proper lower semicontinuous
`f`, a continuously differentiable slice `fun z ↦ H (z, 0)`, and `0 < t`, a PALM
sweep from `(x, 0)` with coefficients `t` and `1` reaches `(xNext, 0)` exactly when
`xNext` globally minimizes `f` plus the linearization of the slice at `x` and the
quadratic penalty with coefficient `t / 2`. -/
theorem mem_linearizedSweep_zeroBlock_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hSmooth : ContDiff ℝ 1 (fun z ↦ H (z, 0)))
    (hProper : WithTop.IsProper f) (hLsc : LowerSemicontinuous f) (ht : 0 < t) :
    let h := fun z ↦ H (z, 0)
    (xNext, 0) ∈ PALM.linearizedSweep f (fun _ ↦ 0) H t 1 (x, 0) ↔
      IsMinOn (fun z ↦ f z + WithTop.some
        (inner ℝ (z - x) (gradient h x) + (t / 2) * ‖z - x‖ ^ 2)) Set.univ xNext := by
  -- The remaining PALM model is the proximal forward-backward model on the slice at zero.
  exact mem_linearizedSweep_iff_of_subsingleton
    (hSub := ⟨fun _ _ ↦ PiLp.ext (fun i ↦ Fin.elim0 i)⟩)
    f (fun _ ↦ 0) H (x, 0) (xNext, 0) ht zero_lt_one

/-- For proper lower semicontinuous block costs `f` and `g`, a jointly `C¹` coupling
`H`, and positive coefficients `c` and `d`, a legal linearized sweep from `s` to
`t` is equivalent to two forward-backward proximal steps. The first gradient
fixes the old second block `s.2`, and the second fixes the updated first block `t.1`. -/
theorem mem_linearizedSweep_prox_iff
    (s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (hSmooth : ContDiff ℝ 1 H) (hc : 0 < c) (hd : 0 < d) :
    t ∈ PALM.linearizedSweep f g H c d s ↔
      t.1 ∈ Moreau.prox f c (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1) ∧
      t.2 ∈ Moreau.prox g d (s.2 - d⁻¹ • gradient (fun y ↦ H (t.1, y)) s.2) := by
  -- Read the two models in sweep order and apply the same proximal identity to each.
  rw [PALM.mem_linearizedSweep_iff_of_pos f g H c d s t hc hd]
  exact and_congr
    (Moreau.mem_prox_sub_inv_smul_iff f s.1 t.1 (gradient (fun x ↦ H (x, s.2)) s.1)
      c (ne_of_gt hc)).symm
    (Moreau.mem_prox_sub_inv_smul_iff g s.2 t.2 (gradient (fun y ↦ H (t.1, y)) s.2)
      d (ne_of_gt hd)).symm

end PALM
