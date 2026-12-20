/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Strategy

/-!
# Descent laws for normal matrices

For a fixed similarity oracle, unitary diagonalizability of complex normal
matrices transports backward along the descent strategy and lifts from the
lower-right block of the head-tail decomposition. These laws can be supplied
explicitly as proof data for the square strategy.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- An explicit pair of transport and lift laws for normal spectral descent
with a fixed similarity oracle. -/
structure NormalDescentHooks
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι) where
  transport :
    SquareStrategyTransportType NormalSpectral_P (normal_strategy_core oracle)
  lift :
    SquareStrategyLiftType NormalSpectral_P (normal_strategy_core oracle)

/-- For the strategy with the given oracle, the normal spectral predicate
transports from a reachable matrix back to the starting matrix along equality
or unitary similarity. -/
noncomputable def normal_transport_hook
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι) :
    SquareStrategyTransportType NormalSpectral_P (normal_strategy_core oracle) := by
  intro ι fι dι oι nι A B hrel hPB hNormalA
  rcases hrel with hBA | hBA
  · subst B
    exact hPB hNormalA
  · rcases hBA with ⟨t, rfl⟩
    exact normalSpectral_transport_unitarySimilarity t.1 A (t.1ᴴ * A * t.1) t.2 rfl
      (hPB (isNormalMatrix_unitarySimilarity t.2 hNormalA))

/-- For the strategy with the given oracle, lift the normal spectral predicate
from the lower-right block of the head-tail decomposition to the descent-ready
matrix. For a normal matrix, readiness gives vanishing off-diagonal blocks. -/
noncomputable def normal_lift_hook
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι) :
    SquareStrategyLiftType NormalSpectral_P (normal_strategy_core oracle) := by
  intro ι fι dι oι nι A hA hTailP hNormalA
  let e := headTailEquiv (α := ι)
  let A' := Matrix.reindex e e A
  have hReady : NormalBlockReady ι A := by
    cases hA with
    | inl hNotNormal => exact False.elim (hNotNormal hNormalA)
    | inr hReady => exact hReady
  rcases hReady with ⟨h12, h21⟩
  have hTailNormal : IsNormalMatrix A'.toBlocks₂₂ := by
    exact isNormalMatrix_tail_of_zero_offdiag A' (isNormalMatrix_reindex e hNormalA) h12 h21
  have hTailSpec : HasNormalSpectral A'.toBlocks₂₂ := by
    exact hTailP hTailNormal
  have hA'Spec : HasNormalSpectral A' :=
    normalSpectral_of_blockReady_reindex A' h12 h21 hTailSpec
  have hBack : HasNormalSpectral (Matrix.reindex e.symm e.symm A') :=
    normalSpectral_reindex e.symm hA'Spec
  simpa [A', e] using! hBack

/-- Pair the transport and lower-right block lift laws for the given similarity
oracle. -/
noncomputable def normal_descent_hooks
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι) :
    NormalDescentHooks oracle where
  transport := normal_transport_hook oracle
  lift := normal_lift_hook oracle

/-- Use the transport and lift fields of the supplied pair as the square-strategy
proof data for the same similarity oracle. -/
noncomputable def normal_strategy_proof
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι)
    (hooks : NormalDescentHooks oracle) :
    SquareStrategyProofData ℂ NormalSpectral_P (normal_strategy_core oracle) where
  transport := hooks.transport
  lift := hooks.lift

end MatDecompFormal.Instances
