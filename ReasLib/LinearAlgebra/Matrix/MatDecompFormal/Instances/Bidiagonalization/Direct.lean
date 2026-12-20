/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Bidiagonalization.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex

/-!
# Bidiagonalization Direct Hooks

This file packages the target-specific proof hooks needed by the rectangular
descent template for oracle-routed unitary bidiagonalization.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

variable {𝕜 : Type v} [RCLike 𝕜]

/-- Transport and lower-right block lifting laws for rectangular unitary bidiagonalization
with a given family of step oracles. -/
structure BidiagonalizationDescentHooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n) where
  proofData :
    RectStrategyProofData 𝕜 (Bidiagonalization_P 𝕜)
      (bidiagonalization_strategy_core 𝕜 oracle)

/-- Transport unitary bidiagonalizability from a strategy predecessor back to the
original matrix along equality or a two-sided unitary transformation. -/
noncomputable def bidiagonalization_transport_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n) :
    RectStrategyTransportType (Bidiagonalization_P 𝕜)
      (bidiagonalization_strategy_core 𝕜 oracle) := by
  intro m n fm dm om nm fn dn on nn A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    exact bidiagonalization_transport_equivalence t.1.1 t.1.2 A
      (t.1.1ᴴ * A * t.1.2) t.2.1 t.2.2 rfl hPB

/-- Lift a unitary bidiagonalization of the lower-right block to the original matrix
when both off-diagonal head-tail blocks vanish. -/
noncomputable def bidiagonalization_lift_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n) :
    RectStrategyLiftType (Bidiagonalization_P 𝕜)
      (bidiagonalization_strategy_core 𝕜 oracle) := by
  intro m n fm dm om nm fn dn on nn A hA hTail
  let er := headTailLexEquiv (α := m)
  let ec := headTailLexEquiv (α := n)
  let Ablk : Matrix (Unit ⊕ₗ BidiagonalRowTail m) (Unit ⊕ₗ BidiagonalColTail n) 𝕜 :=
    Matrix.reindex er ec A
  have hTailBi : HasUnitaryBidiagonalization Ablk.toBlocks₂₂ := by
    exact hTail
  have hLift :
      HasUnitaryBidiagonalization
        (Matrix.reindex
          (sumToLexEquiv Unit (BidiagonalRowTail m))
          (sumToLexEquiv Unit (BidiagonalColTail n))
          (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ :
            Matrix (Unit ⊕ BidiagonalRowTail m) (Unit ⊕ BidiagonalColTail n) 𝕜)) := by
    exact bidiagonalization_of_ready_blocks
      Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂
      hA.1 hA.2 hTailBi
  have hBlkBi : HasUnitaryBidiagonalization Ablk := by
    rw [reindex_sumToLex_fromBlocks] at hLift
    exact (fromBlocks_toBlocks Ablk) ▸ hLift
  have hOrig :
      HasUnitaryBidiagonalization (Matrix.reindex er.symm ec.symm Ablk) :=
    bidiagonalization_reindex_strictMono er.symm ec.symm
      (by
        intro a b hab
        have hxy' : er (er.symm a) < er (er.symm b) := by
          simpa using hab
        exact (headTailLexEquiv_strictMono (α := m)).lt_iff_lt.mp hxy')
      (by
        intro a b hab
        have hxy' : ec (ec.symm a) < ec (ec.symm b) := by
          simpa using hab
        exact (headTailLexEquiv_strictMono (α := n)).lt_iff_lt.mp hxy')
      hBlkBi
  simpa [Ablk, er, ec, reindex_reindex] using! hOrig

/-- Assemble the transport and lower-right block lifting laws for the given family of
unitary bidiagonalization step oracles. -/
noncomputable def bidiagonalization_descent_hooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n) :
    BidiagonalizationDescentHooks oracle where
  proofData :=
    { transport := bidiagonalization_transport_hook oracle
      lift := bidiagonalization_lift_hook oracle }

/-- Extract the rectangular descent proof data for the given unitary bidiagonalization
oracle family from its transport and lift bundle. -/
noncomputable def bidiagonalization_strategy_proof
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n)
    (hooks : BidiagonalizationDescentHooks oracle) :
    RectStrategyProofData 𝕜 (Bidiagonalization_P 𝕜)
      (bidiagonalization_strategy_core 𝕜 oracle) :=
  hooks.proofData

/-! ## Boundary-aware fixed-right-head hooks -/

/-- Transport and lower-right block lifting laws for rectangular descent with a right
unitary factor fixing the least column coordinate when columns are nonempty. The
recursive predicate also allows an empty column type. -/
structure BidiagonalizationBoundaryDescentHooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n) where
  proofData :
    RectStrategyProofData 𝕜 (BidiagonalizationFixedRightHead_P 𝕜)
      (bidiagonalization_boundary_strategy_core 𝕜 oracle)

/-- Transport fixed-right-head bidiagonalizability back from a strategy predecessor
along equality or a two-sided unitary transformation whose right factor fixes the
least column coordinate. The empty-column case of the predicate is preserved. -/
noncomputable def bidiagonalization_boundary_transport_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n) :
    RectStrategyTransportType (BidiagonalizationFixedRightHead_P 𝕜)
      (bidiagonalization_boundary_strategy_core 𝕜 oracle) := by
  intro m n fm dm om nm fn dn on nn A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    rcases hPB with ⟨_hn, hfixed⟩ | hEmpty
    · exact Or.inl ⟨nn,
        bidiagonalization_transport_equivalence_fixedRightHead
          t.1.1 t.1.2 A (t.1.1ᴴ * A * t.1.2)
          t.2.1 t.2.2.1 t.2.2.2 rfl hfixed⟩
    · exact Or.inr hEmpty

/-- Lift fixed-right-head bidiagonalizability from a nonempty column tail whose right
factor fixes the least tail column. This preserves the head row's allowed entry in
that column. With an empty column tail, vanishing of the lower-left block suffices. -/
noncomputable def bidiagonalization_boundary_lift_hook
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n) :
    RectStrategyLiftType (BidiagonalizationFixedRightHead_P 𝕜)
      (bidiagonalization_boundary_strategy_core 𝕜 oracle) := by
  intro m n fm dm om nm fn dn on nn A hA hTail
  let er := headTailLexEquiv (α := m)
  let ec := headTailLexEquiv (α := n)
  let Ablk : Matrix (Unit ⊕ₗ BidiagonalRowTail m) (Unit ⊕ₗ BidiagonalColTail n) 𝕜 :=
    Matrix.reindex er ec A
  have hLift :
      HasUnitaryBidiagonalizationFixedRightHead
        (Matrix.reindex
          (sumToLexEquiv Unit (BidiagonalRowTail m))
          (sumToLexEquiv Unit (BidiagonalColTail n))
          (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ :
            Matrix (Unit ⊕ BidiagonalRowTail m) (Unit ⊕ BidiagonalColTail n) 𝕜)) := by
    have hTail' :
        BidiagonalizationFixedRightHead_P 𝕜 (RectUniverse.ofMatrix Ablk.toBlocks₂₂) :=
      hTail
    rcases hTail' with ⟨hnTail, hTailFixed⟩ | hEmpty
    · exact @bidiagonalization_of_boundary_ready_blocks 𝕜 _
        (BidiagonalRowTail m) (BidiagonalColTail n) _ _ _ _ _ _ hnTail
        Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂
        hA.1 hA.2 hTailFixed
    · exact bidiagonalization_fixedRightHead_empty_tail (emptyCols := hEmpty)
        Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ hA.1
  have hBlkFixed : HasUnitaryBidiagonalizationFixedRightHead Ablk := by
    rw [reindex_sumToLex_fromBlocks] at hLift
    exact (fromBlocks_toBlocks Ablk) ▸ hLift
  have hOrig :
      HasUnitaryBidiagonalizationFixedRightHead (Matrix.reindex er.symm ec.symm Ablk) :=
    bidiagonalizationFixedRightHead_reindex_strictMono er.symm ec.symm
      (by
        intro a b hab
        have hxy' : er (er.symm a) < er (er.symm b) := by
          simpa using hab
        exact (headTailLexEquiv_strictMono (α := m)).lt_iff_lt.mp hxy')
      (by
        intro a b hab
        have hxy' : ec (ec.symm a) < ec (ec.symm b) := by
          simpa using hab
        exact (headTailLexEquiv_strictMono (α := n)).lt_iff_lt.mp hxy')
      hBlkFixed
  exact Or.inl ⟨nn, by
    change @HasUnitaryBidiagonalizationFixedRightHead 𝕜 _ m n fm dm om fn dn on nn A
    simpa [Ablk, er, ec, reindex_reindex] using hOrig⟩

/-- Assemble transport and lower-right block lifting laws for the given boundary step
oracles, including the lift with an empty column tail. -/
noncomputable def bidiagonalization_boundary_descent_hooks
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n) :
    BidiagonalizationBoundaryDescentHooks oracle where
  proofData :=
    { transport := bidiagonalization_boundary_transport_hook oracle
      lift := bidiagonalization_boundary_lift_hook oracle }

/-- Extract the rectangular descent proof data for the given boundary oracle family
and its fixed-right-head predicate from the transport and lift bundle. -/
noncomputable def bidiagonalization_boundary_strategy_proof
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n)
    (hooks : BidiagonalizationBoundaryDescentHooks oracle) :
    RectStrategyProofData 𝕜 (BidiagonalizationFixedRightHead_P 𝕜)
      (bidiagonalization_boundary_strategy_core 𝕜 oracle) :=
  hooks.proofData

end MatDecompFormal.Instances
