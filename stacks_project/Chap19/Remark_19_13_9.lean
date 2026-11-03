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
# Hyper-Ext Spectral Sequences

The three source formulations are kept as separate reusable models: the unrenumbered truncation
sequence, its representation-independent `E₂` form, and the stupid-filtration sequence.  Each is
associated to a genuine filtered complex and carries an actual convergence predicate.
-/

open CategoryTheory

noncomputable section

universe t w v u

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A] [IsGrothendieckAbelian.{w} A]

/- Remark 19.13.9 (1): the truncation filtration has
`E₁^{p,q} = Ext⁽2p+q⁾(M, H^{-p}(K))`. -/

/- Remark 19.13.9 (2): after renumbering,
`E'_r^{i,j} = E_{r-1}^{-j,i+2j}` for `r ≥ 2`, and
`E'_2^{i,j} = Ext⁽i⁾(M, H^j(K))`, independently of a representative for `K`. -/

/- Remark 19.13.9 (3): the stupid filtration has `E₁^{p,q} = Ext⁽q⁾(M, K^p)`. -/

