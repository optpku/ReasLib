/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import ReasLib.Analysis.Calculus.Gradient.ProdL2
public import ReasLib.Optimization.Proximal.RealValued.Nonconvex

/-!
# Two-block proximal coordinate descent

The objective on the Hilbert product is the sum of two real-valued block
costs and a coupling. An orbit takes a proximal gradient step on each block,
with the gradient of the second slice evaluated at the updated first
block. The two block step sizes may vary independently across iterations.
-/

public section
noncomputable section
namespace BCD
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Composite two-block objective with the Hilbert product norm. -/
@[expose] def objective (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ)
    (z : WithLp 2 (E × F)) : ℝ := f z.fst + g z.snd + H z
variable [CompleteSpace E] [CompleteSpace F]
/-- Sequential proximal alternating gradient updates. The second block uses the
already updated first block. Regularity, stepsize and compactness assumptions
are supplied separately to theorems. -/
@[expose] def IsOrbit (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ)
    (c d : ℕ → ℝ) (z : ℕ → WithLp 2 (E × F)) : Prop :=
  (∀ k, (z (k+1)).fst ∈ prox[(c k • f).toEReal]
    ((z k).fst - c k • gradient (fun u => H (WithLp.toLp 2 (u,(z k).snd))) (z k).fst)) ∧
  (∀ k, (z (k+1)).snd ∈ prox[(d k • g).toEReal]
    ((z k).snd - d k • gradient (fun v => H (WithLp.toLp 2 ((z (k+1)).fst,v))) (z k).snd))
end BCD
