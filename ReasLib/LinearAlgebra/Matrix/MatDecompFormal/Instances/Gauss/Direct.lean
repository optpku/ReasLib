/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Strategy

/-!
# Gauss Rank Normal Form Direct Hooks

Proof-side hooks needed by the rectangular descent template.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

variable {R : Type v} [Semiring R]

/-- Backward transport and lower-right slice lift laws for Gauss rank normal form,
bundled as rectangular descent proof data for the strategy determined by `oracle`. -/
structure GaussRankDescentHooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n) where
  proofData :
    RectStrategyProofData R GaussRank_P (gauss_strategy_core oracle)

/-- If `B` is reachable from `A` in the Gauss strategy determined by `oracle`,
then attainability of Gauss rank normal form for `B` implies attainability for `A`. -/
noncomputable def gauss_transport_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n) :
    RectStrategyTransportType GaussRank_P (gauss_strategy_core oracle) := by
  intro m n fm dm om nm fn dn on nn A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    exact gauss_transport_twoSidedUnits t.1.1 t.1.2 A
      (t.1.1 * A * t.1.2) t.2.1 t.2.2 rfl hPB

/-- For a matrix ready for descent in the Gauss strategy determined by `oracle`,
attainability of Gauss rank normal form for its lower-right slice implies attainability
for the whole matrix. -/
noncomputable def gauss_lift_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n) :
    RectStrategyLiftType GaussRank_P (gauss_strategy_core oracle) := by
  intro m n fm dm om nm fn dn on nn A hA hTail
  let er := headTailEquiv (α := m)
  let ec := headTailEquiv (α := n)
  let A' := Matrix.reindex er ec A
  rcases hA with hZero | hBlock
  · rw [hZero]
    exact hasGaussRankNormalForm_zero
  · rcases hBlock with ⟨h11, h12, h21⟩
    have hTailNF : HasGaussRankNormalForm A'.toBlocks₂₂ := by
      exact hTail
    have hA'NF : HasGaussRankNormalForm A' :=
      gauss_of_blockReady_reindex A' h11 h12 h21 hTailNF
    have hBack : HasGaussRankNormalForm (Matrix.reindex er.symm ec.symm A') :=
      hasGaussRankNormalForm_reindex er.symm ec.symm hA'NF
    simpa [A', er, ec, GaussRank_P] using! hBack

/-- Assemble the backward transport and lower-right slice lift laws for the Gauss
strategy determined by `oracle`. -/
noncomputable def gauss_descent_hooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n) :
    GaussRankDescentHooks oracle where
  proofData :=
    { transport := gauss_transport_hook oracle
      lift := gauss_lift_hook oracle }

/-- Extract the rectangular strategy proof data from the supplied Gauss descent
hooks for `oracle`. -/
noncomputable def gauss_strategy_proof
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    (hooks : GaussRankDescentHooks oracle) :
    RectStrategyProofData R GaussRank_P (gauss_strategy_core oracle) :=
  hooks.proofData

end MatDecompFormal.Instances
