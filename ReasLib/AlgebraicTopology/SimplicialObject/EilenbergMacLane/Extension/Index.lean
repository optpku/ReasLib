/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Disk
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Eilenberg-MacLane extension objects and summand indices

This file owns the Dold-Kan image of the disk complex together with the two-family summand index
and its partial pullback along simplex operators.  The index and pull use Mathlib's initial-face
(`d₀`) convention; the source final-face convention is transported in the separate
`Extension.SourceIndex` leaf.  The degreewise coproduct and short-complex APIs are separate
downstream leaves.

@stack 0192
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]

section

variable [HasFiniteCoproducts 𝒜]

/-- Degree-`n` summands of the Eilenberg-MacLane extension: epimorphisms to degree `k` or to
degree `k + 1`. -/
@[stacks 0192 "Eilenberg-MacLane extension summand index"]
abbrev Index (k n : ℕ) :=
  SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌ ⊕
    SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌

namespace Index

/-- A degree-`k` epimorphism, viewed as a lower summand of the extension. -/
@[stacks 0192 "lower Eilenberg-MacLane extension summand"]
abbrev lower {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌) : Index k n :=
  .inl a

/-- A degree-`k + 1` epimorphism, viewed as an upper summand of the extension. -/
@[stacks 0192 "upper Eilenberg-MacLane extension summand"]
abbrev upper {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌) : Index k n :=
  .inr a

/-- The common map `[n] ⟶ [k + 1]` represented by an extension index. -/
@[stacks 0192 "d₀-oriented Eilenberg-MacLane extension index map"]
def hom {k n : ℕ} : Index k n → (⦋n⦌ ⟶ ⦋k + 1⦌)
  | .inl a => a.hom ≫ SimplexCategory.δ 0
  | .inr a => a.hom

/-- The extension index viewed as an index in the canonical Dold-Kan splitting. -/
@[stacks 0192 "Eilenberg-MacLane extension splitting index"]
def toSplitIndex {k n : ℕ} :
    Index k n → SimplicialObject.Splitting.IndexSet (Opposite.op ⦋n⦌)
  | .inl a => ⟨Opposite.op ⦋k⦌, ⟨a.hom, a.property⟩⟩
  | .inr a => ⟨Opposite.op ⦋k + 1⦌, ⟨a.hom, a.property⟩⟩

/-- Pull an extension index along `[m] ⟶ [n]`. A result of `none` means that the corresponding
summand is mapped to zero. -/
@[stacks 0192 "d₀-oriented partial reindexing of Eilenberg-MacLane extension summands"]
noncomputable def pull {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) : Option (Index k m) :=
  if hfull : Function.Surjective ((φ ≫ hom a).toOrderHom) then
    some (.inr
      ⟨φ ≫ hom a, (SimplexCategory.epi_iff_surjective).2 hfull⟩)
  else if hlen : (⦋k + 1⦌ : SimplexCategory).len =
      (image (φ ≫ hom a)).len + 1 then
    if _ : (image.ι (φ ≫ hom a)).toOrderHom 0 ≠ 0 then
      some (.inl
        ⟨factorThruImage (φ ≫ hom a) ≫
            eqToHom
              (SimplexCategory.ext
                (Nat.add_right_cancel hlen.symm)),
          inferInstance⟩)
    else
      none
  else
    none

end Index

end

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension
