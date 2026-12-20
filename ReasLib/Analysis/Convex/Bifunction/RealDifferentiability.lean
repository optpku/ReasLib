/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Differentiability of real-valued bifunctions in coordinates

`Bifunction.packedRealKernel` represents a real-valued bifunction on the concatenation
of its two coordinate blocks. Fréchet differentiability at a pair is equivalent to
Fréchet differentiability of the packed kernel at the concatenated point, since
packing and splitting are continuous linear maps.

`Bifunction.packedRealGradientAt` evaluates the packed Fréchet derivative on the
coordinate basis vectors and returns the resulting components in two blocks.
-/

@[expose] public section

namespace Bifunction

/-- The packed real-valued map on `ℝ^(m+n)` associated to a saddle kernel `K`. -/
def packedRealKernel {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) :
    (Fin (m + n) → ℝ) → ℝ :=
  fun z ↦ K (fun i ↦ z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd m j))

/-- The split Fréchet-derivative vector of the packed real saddle kernel at `(u, v)`. -/
noncomputable def packedRealGradientAt {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  (fun i =>
    fderiv ℝ (packedRealKernel K) (Fin.append u v) (Pi.single (Fin.castAdd n i) 1),
    fun j =>
      fderiv ℝ (packedRealKernel K) (Fin.append u v) (Pi.single (Fin.natAdd m j) 1))

/-- Differentiability of the product map
`Function.uncurry K` is equivalent to differentiability of the packed map under `Fin.append`. -/
lemma uncurriedDifferentiableAt_iff_packedRealDifferentiableAt
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ} :
    DifferentiableAt ℝ (Function.uncurry K) (u, v) ↔
      DifferentiableAt ℝ (packedRealKernel K) (Fin.append u v) := by
  let pack : ((Fin m → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (m + n) → ℝ) :=
    { toLinearMap :=
        { toFun := fun p ↦ Fin.append p.1 p.2
          map_add' := by
            intro p q
            ext i
            cases i using Fin.addCases <;> simp [Fin.append]
          map_smul' := by
            intro a p
            ext i
            cases i using Fin.addCases <;> simp [Fin.append] }
      cont := by
        exact (Fin.appendHomeomorph (X := ℝ) m n).continuous_toFun }
  let split : (Fin (m + n) → ℝ) →L[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
    { toLinearMap :=
        { toFun := fun z ↦ ((fun i ↦ z (Fin.castAdd n i)), (fun j ↦ z (Fin.natAdd m j)))
          map_add' := by
            intro z w
            ext <;> simp
          map_smul' := by
            intro a z
            ext <;> simp }
      cont := by
        exact (Fin.appendHomeomorph (X := ℝ) m n).continuous_invFun }
  have hPackEq : packedRealKernel K ∘ pack = Function.uncurry K := by
    funext p
    rcases p with ⟨x, y⟩
    change K (fun i => Fin.append x y (Fin.castAdd n i))
      (fun j => Fin.append x y (Fin.natAdd m j)) = K x y
    simp
  constructor
  · intro h
    -- Restrict the uncurried map along the linear splitting of packed coordinates.
    have hsplit : split (Fin.append u v) = (u, v) := by
      change ((fun i => Fin.append u v (Fin.castAdd n i)),
        (fun j => Fin.append u v (Fin.natAdd m j))) = (u, v)
      simp
    have h' : DifferentiableAt ℝ (Function.uncurry K) (split (Fin.append u v)) := by
      rw [hsplit]
      exact h
    have hcomp : DifferentiableAt ℝ ((Function.uncurry K) ∘ split) (Fin.append u v) :=
      h'.comp (Fin.append u v) split.differentiableAt
    exact hcomp
  · intro h
    -- Conversely, compose the packed map with the linear packing map `(u, v) ↦ Fin.append u v`.
    have hcomp : DifferentiableAt ℝ (packedRealKernel K ∘ pack) (u, v) :=
      h.comp (u, v) pack.differentiableAt
    simpa [hPackEq] using hcomp

end Bifunction
