/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Strategy

/-!
# Singular Value Decomposition Direct Hooks

This file packages the proof-side hooks needed by the rectangular descent
template for SVD. Both the two-sided unitary transport and the head-tail block
lift are proved concretely.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/--
An explicit record of the backward transport and head-tail lift laws for the
complex rectangular SVD strategy determined by a family of two-sided unitary
oracles.
-/
structure SVDDescentHooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n) where
  proofData :
    RectStrategyProofData ℂ SVD_P (svd_strategy_core oracle)

/--
For the strategy determined by the oracle family, existence of an SVD for
`B` implies existence of an SVD for `A` when `B` is reachable from `A`
by equality or a two-sided unitary transformation.
-/
noncomputable def svd_transport_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n) :
    RectStrategyTransportType SVD_P (svd_strategy_core oracle) := by
  intro m n fm dm om nm fn dn on nn A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    exact svd_transport_twoSidedUnitary t.1.1 t.1.2 A
      (t.1.1ᴴ * A * t.1.2) t.2.1 t.2.2 rfl hPB

/--
Existence of an SVD for the lower-right slice gives an SVD for the whole
matrix when its head-tail reindexing has a nonnegative real head entry and
both off-diagonal blocks vanish.
-/
noncomputable def svd_lift_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n) :
    RectStrategyLiftType SVD_P (svd_strategy_core oracle) := by
  intro m n fm dm om nm fn dn on nn A hA hTail
  let er := headTailEquiv (α := m)
  let ec := headTailEquiv (α := n)
  let A' := Matrix.reindex er ec A
  rcases hA with ⟨σ, hσ, h11, h12, h21⟩
  have hTailSVD : HasSVD A'.toBlocks₂₂ := by
    exact hTail
  have hA'SVD : HasSVD A' :=
    svd_of_blockReady_reindex A' σ hσ h11 h12 h21 hTailSVD
  have hBack : HasSVD (Matrix.reindex er.symm ec.symm A') :=
    svd_reindex er.symm ec.symm hA'SVD
  simpa [A', er, ec] using! hBack

/--
Assemble backward SVD transport and head-tail lifting into the law record
for the complex rectangular strategy determined by the oracle family.
-/
noncomputable def svd_descent_hooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n) :
    SVDDescentHooks oracle where
  proofData :=
    { transport := svd_transport_hook oracle
      lift := svd_lift_hook oracle }

/--
Project the supplied SVD descent laws to the rectangular strategy law record
for the oracle family.
-/
noncomputable def svd_strategy_proof
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n)
    (hooks : SVDDescentHooks oracle) :
    RectStrategyProofData ℂ SVD_P (svd_strategy_core oracle) :=
  hooks.proofData

end MatDecompFormal.Instances
