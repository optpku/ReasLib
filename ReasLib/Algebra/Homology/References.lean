/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/Bifunctor.lean
  StacksCore/Algebra/Homology/BifunctorAssociator.lean
  StacksCore/Algebra/Homology/BifunctorHomotopy.lean
  StacksCore/Algebra/Homology/ComplexShapeSigns.lean
  StacksCore/Algebra/Homology/HomologicalComplex.lean
  StacksCore/Algebra/Homology/HomologySequenceLemmas.lean
  StacksCore/Algebra/Homology/Homotopy.lean
-/

module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.BifunctorAssociator
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Homotopy
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for complexes, homotopies and bifunctors -/

add_to_stacks 010E HomologicalComplex

add_to_stacks 010W "together with `Homotopy.compRight`. The Stacks family `c_{i+1} ∘ h_i ∘ a_i`
  is `(h.compRight c).compLeft a`, whose components are `a.f i ≫ h.hom i j ≫ c.f j`
  definitionally, so composing the two one-sided lemmas is the whole of the tag and needs no
  declaration of its own." Homotopy.compLeft
add_to_stacks 010W "together with `Homotopy.compLeft`; see the comment there." Homotopy.compRight

add_to_stacks 010X "the morphism `a` together with a `b` and the two homotopies; `A` and `B` are
  *homotopy equivalent* when `Nonempty (HomotopyEquiv A B)`, which Mathlib does not name
  separately." HomotopyEquiv

add_to_stacks 0110 "part 1" Homotopy.homologyMap_eq

add_to_stacks 0111 "the exact sequence itself, as a `ComposableArrows C 5` for one step of the
  complex shape; the doubly infinite sequence is the family of these over all steps."
  HomologicalComplex.HomologySequence.composableArrows₅_exact

add_to_stacks 0112 "the cochain-complex case of 010W, and the same two declarations: both are
  stated for an arbitrary `ComplexShape`." Homotopy.compLeft
add_to_stacks 0112 "together with `Homotopy.compLeft`; see the comment there." Homotopy.compRight

add_to_stacks 0113 "the cochain-complex case of 010X; `HomotopyEquiv` is stated for an arbitrary
  `ComplexShape`, so it is the same declaration." HomotopyEquiv

add_to_stacks 0116 "part 1" Homotopy.homologyMap_eq

add_to_stacks 0117 "the exact sequence itself"
  HomologicalComplex.HomologySequence.composableArrows₅_exact
add_to_stacks 0117 "functorial in the short exact sequence; the shift-compatibility clause is
  `CochainComplex.shiftIso_hom_app_comp_δ`, which carries a `(-1)^k` on the connecting map that
  the Stacks wording does not lead you to expect — see the module docstring."
  HomologicalComplex.HomologySequence.mapComposableArrows₅

add_to_stacks 012Z "the sign convention: `π (p, q) = p + q`, `ε₁ = 1`, `ε₂ (p, q) = c.ε p`"
  ComplexShape.instTotalComplexShape
add_to_stacks 012Z "the tag's sign `(-1)^p`, as `(up ℤ).ε p`" ComplexShape.ε_up_ℤ

add_to_stacks 08BI "the bifunctor case: `Tot(Tot(F₁₂(K₁, K₂)) ⊗ K₃) ≅ Tot(K₁ ⊗ Tot(G₂₃(K₂,
  K₃)))`" HomologicalComplex.mapBifunctorAssociator
add_to_stacks 08BI "the sign compatibility under which `Tot(Tot₁₂)` and `Tot(Tot₂₃)` agree"
  ComplexShape.Associative

add_to_stacks 0A5J "curried `F`, zero morphisms only, any shapes, functorial in both complexes"
  CategoryTheory.Functor.mapBifunctorHomologicalComplex
add_to_stacks 0A5J "the term `K^{p, q} = X^p ⊗ Y^q`"
  CategoryTheory.Functor.mapBifunctorHomologicalComplex_obj_obj_X_X
add_to_stacks 0A5J "the first differential, induced by `d_X` and the identity of `Y^q`"
  CategoryTheory.Functor.mapBifunctorHomologicalComplex_obj_obj_d_f
add_to_stacks 0A5J "the second differential, induced by the identity of `X^p` and `d_Y`"
  CategoryTheory.Functor.mapBifunctorHomologicalComplex_obj_obj_X_d

add_to_stacks 0G6A "point 2 for the bicomplexes `F(K₁, K₂)`: a homotopy in the second variable"
  HomologicalComplex.mapBifunctorMapHomotopy₂

add_to_stacks 0G6B "point 2 for the bicomplexes `F(K₁, K₂)`: a homotopy in the first variable"
  HomologicalComplex.mapBifunctorMapHomotopy₁
