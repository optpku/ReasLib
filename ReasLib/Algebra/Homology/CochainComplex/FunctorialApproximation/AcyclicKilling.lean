/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.FunctorialApproximation

@[expose] public section

/-!
# Functorial approximations killing acyclic complexes

This module refines `FunctorialComplexApproximation` by recording that maps from a fixed family
of complexes become null-homotopic after the comparison map. The refinement itself makes sense
for an arbitrary family; acyclicity and the Grothendieck hypothesis occur only in its existence
theorem.
-/

open CategoryTheory Limits

universe w v u

namespace CochainComplex

variable {I : Type w}

section Neutral

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- A functorial acyclic-killing approximation is a functorial complex approximation such that
every map from a member of `K` becomes null-homotopic after the comparison map. -/
@[stacks 079M "functorial acyclic-killing approximation"]
structure FunctorialAcyclicKilling (K : I → CochainComplex C ℤ) extends
    toApproximation : FunctorialComplexApproximation C where
  /-- Every map from the selected family becomes null-homotopic after entering the
  approximation. -/
  nullHomotopic (i : I) (M : CochainComplex C ℤ) (f : K i ⟶ M) :
    Nonempty (Homotopy (f ≫ toApproximation.ι.app M) 0)

end Neutral

namespace FunctorialAcyclicKilling

section Grothendieck

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The small set of pairs consisting of a test complex and an actual map to `M`. -/
abbrev TestMapIndex (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) : Type w :=
  Σ i : I, Shrink.{w} (K i ⟶ M)

/-- Recover the actual morphism represented by a small test-map index. -/
noncomputable def testMap (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ)
    (a : TestMapIndex K M) : K a.1 ⟶ M :=
  (equivShrink (K a.1 ⟶ M)).symm a.2

/-- The index associated with a specified test morphism. -/
noncomputable def testMapIndex (K : I → CochainComplex C ℤ) {M : CochainComplex C ℤ}
    (i : I) (f : K i ⟶ M) : TestMapIndex K M :=
  ⟨i, equivShrink (K i ⟶ M) f⟩

/-- Shrinking the index does not change its represented morphism. -/
@[simp]
theorem testMap_testMapIndex (K : I → CochainComplex C ℤ) {M : CochainComplex C ℤ}
    (i : I) (f : K i ⟶ M) : testMap K M (testMapIndex K i f) = f := by
  exact (equivShrink (K i ⟶ M)).symm_apply_apply f

/-- The coproduct of all test complexes with their chosen maps to `M`. -/
noncomputable abbrev testCoproduct (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) :=
  ∐ (fun a : TestMapIndex K M ↦ K a.1)

/-- The corresponding coproduct of identity mapping cones. -/
noncomputable abbrev coneCoproduct (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) :=
  ∐ (fun a : TestMapIndex K M ↦ mappingCone (𝟙 (K a.1)))

/-- The universal evaluation map from all indexed test morphisms. -/
noncomputable def evaluation (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) :
    testCoproduct K M ⟶ M :=
  Sigma.desc (testMap K M)

/-- The coproduct of the actual inclusions into the identity mapping cones. -/
noncomputable def coneInclusion (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) :
    testCoproduct K M ⟶ coneCoproduct K M :=
  Sigma.desc (fun a ↦ mappingCone.inr (𝟙 (K a.1)) ≫
    Sigma.ι (fun b : TestMapIndex K M ↦ mappingCone (𝟙 (K b.1))) a)

/-- The source construction attaches identity cones along all test morphisms. -/
noncomputable def approximationComplex (K : I → CochainComplex C ℤ)
    (M : CochainComplex C ℤ) : CochainComplex C ℤ :=
  pushout (evaluation K M) (coneInclusion K M)

/-- The comparison is the first coprojection of the actual pushout. -/
noncomputable def comparison (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ) :
    M ⟶ approximationComplex K M :=
  pushout.inl (evaluation K M) (coneInclusion K M)

/-- Each attached cone maps to the pushout through its specified coproduct inclusion. -/
noncomputable def attachedConeMap (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ)
    (a : TestMapIndex K M) : mappingCone (𝟙 (K a.1)) ⟶ approximationComplex K M :=
  Sigma.ι (fun b : TestMapIndex K M ↦ mappingCone (𝟙 (K b.1))) a ≫
    pushout.inr (evaluation K M) (coneInclusion K M)

set_option backward.isDefEq.respectTransparency false in
/-- The attaching equation identifies the image of each test morphism. -/
@[reassoc (attr := simp)]
theorem testMap_comparison (K : I → CochainComplex C ℤ) (M : CochainComplex C ℤ)
    (a : TestMapIndex K M) :
    testMap K M a ≫ comparison K M =
      mappingCone.inr (𝟙 (K a.1)) ≫ attachedConeMap K M a := by
  have h := congrArg (fun f ↦ Sigma.ι (fun b : TestMapIndex K M ↦ K b.1) a ≫ f)
    (pushout.condition (f := evaluation K M) (g := coneInclusion K M))
  simpa [evaluation, coneInclusion, comparison, attachedConeMap, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion into the identity mapping cone has the native explicit nullhomotopy. -/
noncomputable def coneInclusionHomotopy (L : CochainComplex C ℤ) :
    Homotopy (mappingCone.inr (𝟙 L)) 0 := by
  simpa only [Category.id_comp, mappingCone.inr] using
    HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 L)
      (fun j ↦ ⟨j - 1, by change j - 1 + 1 = j; omega⟩)

end Grothendieck

end FunctorialAcyclicKilling

end CochainComplex
