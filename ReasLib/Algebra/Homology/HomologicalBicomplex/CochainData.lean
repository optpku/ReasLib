/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/HomologicalBicomplex.lean
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
import ReasLib.Tactic.StacksAttribute

/-! # Adjacent differentials of a double cochain complex

The two families of adjacent differentials and their relations determine an object of
`HomologicalComplex₂ C (up ℤ) (up ℤ)`. The equivalence extends both differentials by zero
away from adjacent degrees. All categorical structure stays on `HomologicalComplex₂`.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

add_to_stacks 012Y "any complex shapes, any category with zero morphisms; the first index is outer"
  HomologicalComplex₂
add_to_stacks 012Y "rule (1), `d₁ ∘ d₁ = 0`; rule (2) is `d_comp_d` on each column"
  HomologicalComplex₂.d_f_comp_d_f
add_to_stacks 012Y "rule (3), the squares commute; stated with its two sides swapped"
  HomologicalComplex₂.d_comm

add_to_stacks 0G6B "`DoubleComp(𝒜)` as complexes of complexes with outer index `p`, Mathlib's view"
  HomologicalComplex₂
add_to_stacks 0G6A "`DoubleComp(𝒜)` as complexes of complexes with outer index `q`: the flip"
  HomologicalComplex₂.flip

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- **Stacks 012Y.** A double complex: a `ℤ × ℤ`-indexed family of objects with a horizontal and
a vertical differential, such that `d₁ ∘ d₁ = 0`, `d₂ ∘ d₂ = 0` and the squares commute. -/
@[stacks 012Y "the tag's definition, as a structure shaped like `HomologicalComplex`", sga
  "4 XVII 0.4" "case |I| = 2"]
structure CochainData (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The object in bidegree `(p, q)`. -/
  X : ℤ → ℤ → C
  /-- The horizontal differential `d₁^{p, q} : A^{p, q} → A^{p + 1, q}`. -/
  d₁ (p q : ℤ) : X p q ⟶ X (p + 1) q
  /-- The vertical differential `d₂^{p, q} : A^{p, q} → A^{p, q + 1}`. -/
  d₂ (p q : ℤ) : X p q ⟶ X p (q + 1)
  /-- Rule (1): `d₁^{p + 1, q} ∘ d₁^{p, q} = 0`. -/
  d₁_comp_d₁ (p q : ℤ) : d₁ p q ≫ d₁ (p + 1) q = 0 := by cat_disch
  /-- Rule (2): `d₂^{p, q + 1} ∘ d₂^{p, q} = 0`. -/
  d₂_comp_d₂ (p q : ℤ) : d₂ p q ≫ d₂ p (q + 1) = 0 := by cat_disch
  /-- Rule (3): `d₁^{p, q + 1} ∘ d₂^{p, q} = d₂^{p + 1, q} ∘ d₁^{p, q}`. -/
  comm (p q : ℤ) : d₂ p q ≫ d₁ p (q + 1) = d₁ p q ≫ d₂ (p + 1) q := by cat_disch

namespace CochainData

variable (A : CochainData C)

/-- The bicomplex of a double complex. The columns and the outer complex are `CochainComplex.of`,
which extends `d₂` and the horizontal differential by zero away from adjacent degrees; the
horizontal differential `d p (p + 1)` is `CochainComplex.ofHom` with components `d₁ p`. -/
@[implicit_reducible]
def toHomologicalComplex₂ : HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  CochainComplex.of (fun p => CochainComplex.of (A.X p) (A.d₂ p) (A.d₂_comp_d₂ p))
    (fun p => CochainComplex.ofHom (A.d₁ p) fun q => by
      simpa [CochainComplex.of_d] using (A.comm p q).symm)
    fun p => by
      ext q
      simpa using A.d₁_comp_d₁ p q

/-- The bicomplex of a double complex has the same objects. -/
@[simp]
lemma toHomologicalComplex₂_X_X (p q : ℤ) : (A.toHomologicalComplex₂.X p).X q = A.X p q := rfl

/-- The columns of the bicomplex of a double complex have differential `d₂`. -/
@[simp]
lemma toHomologicalComplex₂_X_d (p q : ℤ) :
    (A.toHomologicalComplex₂.X p).d q (q + 1) = A.d₂ p q := by
  simp [toHomologicalComplex₂, CochainComplex.of_d]

/-- The horizontal differential of the bicomplex of a double complex has components `d₁`. -/
@[simp]
lemma toHomologicalComplex₂_d_f (p q : ℤ) :
    (A.toHomologicalComplex₂.d p (p + 1)).f q = A.d₁ p q := by
  simp [toHomologicalComplex₂, CochainComplex.of_d]

end CochainData

/-- The double complex of a bicomplex: its objects, the components of its differential, and the
differentials of its columns. The three rules are `d_f_comp_d_f`, `d_comp_d` on each column, and
`d_comm`. -/
@[implicit_reducible, simps]
def toCochainData (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) : CochainData C where
  X p q := (K.X p).X q
  d₁ p q := (K.d p (p + 1)).f q
  d₂ p q := (K.X p).d q (q + 1)
  d₁_comp_d₁ _ _ := K.d_f_comp_d_f _ _ _ _
  d₂_comp_d₂ p _ := (K.X p).d_comp_d _ _ _
  comm _ _ := (K.d_comm _ _ _ _).symm

/-- **Stacks 012Y**, identified with Mathlib: double complexes are exactly the bicomplexes
`HomologicalComplex₂ C (up ℤ) (up ℤ)`, over any category with zero morphisms. -/
@[simps, stacks 012Y "identified with `HomologicalComplex₂ C (up ℤ) (up ℤ)` by a bijection"]
def CochainData.equivHomologicalComplex₂ (C : Type*) [Category* C] [HasZeroMorphisms C] :
    CochainData C ≃ HomologicalComplex₂ C (up ℤ) (up ℤ) where
  toFun := CochainData.toHomologicalComplex₂
  invFun := toCochainData
  left_inv A := by
    rcases A with ⟨X, d₁, d₂, -, -, -⟩
    simp [toCochainData, CochainData.toHomologicalComplex₂]
  right_inv K := by
    refine HomologicalComplex.ext (funext fun p => HomologicalComplex.ext rfl fun q q' hqq' => ?_)
      fun p p' hpp' => ?_
    · obtain rfl : q + 1 = q' := hqq'
      simp
    · obtain rfl : p + 1 = p' := hpp'
      ext; simp

end HomologicalComplex₂
