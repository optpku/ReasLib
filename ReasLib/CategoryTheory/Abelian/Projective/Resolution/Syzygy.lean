/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.Bounded

/-!
# Syzygies of categorical projective resolutions

This leaf owns the resolution-independent syzygy objects attached to a chosen
`CategoryTheory.ProjectiveResolution`.  The kernels are taken in the ambient
abelian category, so the API is not tied to linear-map representatives in
`ModuleCat`.  Finite coordinate resolutions remain source-facing views.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Category Limits Projective

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X : C}

namespace ProjectiveResolution

/- The object-level owner is deliberately independent of any module presentation. -/

/-- The `n`th syzygy of a chosen projective resolution.  Degree `0` is the target,
degree `1` is the augmentation kernel, and later degrees are kernels of the
successive differentials. -/
@[stacks 0CXC "categorical syzygy of a projective resolution"]
noncomputable def syzygy (P : ProjectiveResolution X) : ℕ → C
  | 0 => X
  | 1 => kernel (P.π.f 0)
  | n + 2 => kernel (P.complex.d (n + 1) n)

/- Proof strategy: unfold `syzygy` at index `0`. -/

/- Proof strategy: unfold `syzygy` at index `1`. -/

/- Proof strategy: unfold `syzygy` in the successor-successor branch. -/

/-- The inclusion of the `(n + 1)`st syzygy into the `n`th resolving term. -/
@[stacks 0CXC "syzygy inclusion"]
noncomputable def inclusion (P : ProjectiveResolution X) (n : ℕ) :
    P.syzygy (n + 1) ⟶ P.complex.X n :=
  match n with
  | 0 => kernel.ι (P.π.f 0)
  | n + 1 => kernel.ι (P.complex.d (n + 1) n)

/-- The canonical map from the `n`th resolving term to its preceding syzygy. -/
@[stacks 0CXC "map from a resolving term to its syzygy"]
noncomputable def toSyzygy (P : ProjectiveResolution X) :
    (n : ℕ) → P.complex.X n ⟶ P.syzygy n
  | 0 => P.π.f 0
  | 1 => kernel.lift (P.π.f 0) (P.complex.d 1 0) P.complex_d_comp_π_f_zero
  | n + 2 =>
      kernel.lift (P.complex.d (n + 1) n) (P.complex.d (n + 2) (n + 1))
        (P.complex.d_comp_d (n + 2) (n + 1) n)

/- Proof strategy: split on `n`; use `kernel.condition` in degree zero and the
chain-complex differential relation in the positive cases. -/

/- Proof strategy: identify the row with the augmentation exact row for `n = 0`
and with `P.exact_succ` after factoring the kernel maps for positive `n`. -/

/-- The projective-resolution view of the shared upper support bound on its underlying chain
complex. -/
@[stacks 0CXC "bounded projective resolution"]
abbrev IsBoundedLE (P : ProjectiveResolution X) (d : ℕ) : Prop :=
  ChainComplex.IsBoundedLE P.complex d

/-- An object admits a projective resolution of length at most `d`. -/
@[stacks 0CXC "projective resolution of bounded length"]
def HasLengthLE (X : C) (d : ℕ) : Prop :=
  ∃ P : ProjectiveResolution X, P.IsBoundedLE d

/- Proof strategy: induct on `d` and apply the projective-dimension shift across
the short exact syzygy rows. -/

/- Proof strategy: induct on `n`, using the projective middle term of each
`shortExact` row and the three canonical short-exact dimension inequalities. -/

/- Proof strategy: use `projective_syzygy_iff P d` in the forward direction. -/

/- Proof strategy: use `projective_syzygy_iff P d` in the reverse direction. -/

/- Proof strategy: combine the bounded truncation construction with the syzygy
criterion, then use the chosen projective resolution for the existential clause. -/

end ProjectiveResolution

end CategoryTheory
