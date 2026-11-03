/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence
import StacksCheckRecall

@[expose] public section

/-!
# Source Hyper-Ext Spectral Sequences

The source truncation, its representation-independent renumbering, and the source stupid
filtration are exposed as three fine-grained models sharing the same association and convergence
infrastructure.
-/

open CategoryTheory

noncomputable section

universe t w v u

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A] [IsGrothendieckAbelian.{w} A]

/- Remark 19.13.11 (1): the source truncation filtration has
`E₁^{p,q} = Ext⁽2p+q⁾(H^p(M), K)`. -/

/- Remark 19.13.11 (2): after renumbering,
`E'_r^{i,j} = E_{r-1}^{-j,i+2j}` for `r ≥ 2`, and
`E'_2^{i,j} = Ext⁽i⁾(H^{-j}(M), K)`. -/

/- Remark 19.13.11 (3): the source stupid filtration has
`E₁^{p,q} = Ext⁽q⁾(M^{-p}, K)`. -/

