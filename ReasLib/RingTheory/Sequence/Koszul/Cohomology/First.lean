/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Koszul.Relations

@[expose] public section

/-!
# A degree-one Koszul cohomology model of a finite family

This file gives the pairwise cycle-boundary object denoted `H₁(N, f)` in Stacks tag `05EE` and
its low-degree Ext sequence.  It is the degree-one cohomology model dual to the Koszul chain
complex; it is distinct from the chain-homology owner used by Koszul regularity.
@stack 05EE
-/

noncomputable section

universe u

namespace KoszulComplex.Cohomology.H1

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext
open CategoryTheory.Limits
open HomologicalComplex
open ModuleCat
open Ideal.Quotient (eq_zero_iff_mem)

variable {R : Type u} [CommRing R] {n : ℕ}
variable (f : Fin n → R) (N : Type u) [AddCommGroup N] [Module R N]

/-- The pairwise equations `f i • x j = f j • x i` defining degree-one Koszul cycles. -/
@[stacks 05EE "degree-one Koszul cycle condition"]
def IsCycle (x : Fin n → N) : Prop :=
  ∀ i j, f i • x j = f j • x i

/-- The map whose `(i, j)`-component is `x ↦ f i • x j - f j • x i`. -/
@[stacks 05EE "degree-one Koszul cycle map"]
def cycleMap : (Fin n → N) →ₗ[R] Fin n × Fin n → N :=
  LinearMap.pi fun ij ↦
    (DistribSMul.toLinearMap R N (f ij.1)).comp (LinearMap.proj ij.2) -
      (DistribSMul.toLinearMap R N (f ij.2)).comp (LinearMap.proj ij.1)

/-- The module of degree-one Koszul cycles for `f` with coefficients in `N`. -/
@[stacks 05EE "first Koszul cycles"]
abbrev cycles : Submodule R (Fin n → N) :=
  LinearMap.ker (cycleMap f N)

/-- The pairwise cycle equations are equivalent to membership in `cycles f N`. -/
theorem mem_cycles_iff (x : Fin n → N) :
    x ∈ cycles f N ↔ IsCycle f N x := by
  simp [cycles, cycleMap, IsCycle, funext_iff, sub_eq_zero]

/-- A degree-one Koszul cycle satisfies the pairwise cycle equations. -/
theorem isCycle_of_mem {x : Fin n → N} (hx : x ∈ cycles f N) :
    IsCycle f N x :=
  (mem_cycles_iff f N x).mp hx

/-- The degree-one boundary map `x ↦ (f i • x)ᵢ`. -/
@[stacks 05EE "degree-one Koszul boundary map"]
def boundaryMap : N →ₗ[R] Fin n → N :=
  LinearMap.pi fun i ↦ DistribSMul.toLinearMap R N (f i)

/-- The degree-one boundary map followed by the cycle map is zero. -/
theorem cycleMap_comp_boundaryMap :
    (cycleMap f N).comp (boundaryMap f N) = 0 := by
  ext x ⟨i, j⟩
  change f i • (f j • x) - f j • (f i • x) = 0
  exact sub_eq_zero.mpr (smul_comm (f i) (f j) x)

/-- The three-term cochain complex `N ⟶ Nⁿ ⟶ Nⁿˣⁿ` presenting degree-one Koszul cohomology. -/
@[stacks 05EE "three-term model for degree-one Koszul cohomology"]
def model : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (boundaryMap f N) (cycleMap f N)
    (cycleMap_comp_boundaryMap f N)

/-- The degree-one Koszul cohomology object of the three-term model, denoted `H₁(N, f)` in
Stacks tag `05EE`. -/
@[stacks 05EE "degree-one Koszul cohomology"]
abbrev obj : ModuleCat R :=
  (model f N).homology

/-- The boundary map with codomain restricted to degree-one cycles. -/
@[stacks 05EE "degree-one Koszul boundary into cycles"]
abbrev boundary : N →ₗ[R] cycles f N :=
  (model f N).moduleCatToCycles

/-- The `i`th entry of the boundary of `x` is `f i • x`. -/
@[simp]
theorem boundary_apply (x : N) (i : Fin n) :
    ((boundary f N x : cycles f N) : Fin n → N) i = f i • x := rfl

/-- The explicit quotient of cycles by degree-one boundaries. -/
@[stacks 05EE "cycle-boundary presentation of degree-one Koszul cohomology"]
abbrev Presentation :=
  (model f N).moduleCatLeftHomologyData.H

/-- The canonical comparison from degree-one cohomology to its cycle-boundary presentation. -/
@[stacks 05EE "comparison with the cycle-boundary presentation"]
noncomputable abbrev presentationIso :
    obj f N ≅ ModuleCat.of R (Presentation f N) :=
  (model f N).moduleCatHomologyIso

/-- The linear map from the free module determined by a tuple in `Nⁿ`. -/
@[stacks 05EE "tuple map from the finite free module"]
def tupleHom (x : Fin n → N) : (Fin n → R) →ₗ[R] N :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

/-- The tuple map evaluates a standard basis vector at the corresponding entry. -/
theorem tupleHom_basis (x : Fin n → N) (i : Fin n) :
    tupleHom N x (Pi.basisFun R (Fin n) i) = x i := by
  classical
  simp [tupleHom, Pi.basisFun_apply]

/-- The relation submodule lies in the kernel of the tuple map attached to a cycle. -/
theorem relations_le_ker_tupleHom {x : Fin n → N} (hx : IsCycle f N x) :
    KoszulComplex.relations f ≤ LinearMap.ker (tupleHom N x) := by
  rw [KoszulComplex.relations, KoszulComplex.relationMap, Module.range_piEquiv]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change tupleHom N x (KoszulComplex.relationVector f (i, j)) = 0
  simpa only [KoszulComplex.relationVector, map_sub, map_smul,
    tupleHom_basis, sub_eq_zero] using hx i j

/-- A Koszul cycle induces a map from the relation module. -/
@[stacks 05EE "relation-module map induced by a Koszul cycle"]
def cycleToRelation (x : cycles f N) :
    KoszulComplex.RelationModule f →ₗ[R] N :=
  (KoszulComplex.relations f).liftQ (tupleHom N x)
    (relations_le_ker_tupleHom f N (isCycle_of_mem f N x.2))

/-- Passing from cycles to maps on the relation module preserves addition. -/
theorem cycleToRelation_add (x y : cycles f N) :
    cycleToRelation f N (x + y) = cycleToRelation f N x + cycleToRelation f N y := by
  apply (KoszulComplex.relations f).linearMap_qext
  apply (Pi.basisFun R (Fin n)).ext
  intro i
  change tupleHom N (x + y : cycles f N) (Pi.basisFun R (Fin n) i) =
    tupleHom N x (Pi.basisFun R (Fin n) i) + tupleHom N y (Pi.basisFun R (Fin n) i)
  simp only [tupleHom_basis]
  rfl

/-- Passing from cycles to maps on the relation module preserves scalar multiplication. -/
theorem cycleToRelation_smul (a : R) (x : cycles f N) :
    cycleToRelation f N (a • x) = a • cycleToRelation f N x := by
  apply (KoszulComplex.relations f).linearMap_qext
  apply (Pi.basisFun R (Fin n)).ext
  intro i
  change tupleHom N (a • x : cycles f N) (Pi.basisFun R (Fin n) i) =
    a • tupleHom N x (Pi.basisFun R (Fin n) i)
  simp only [tupleHom_basis]
  rfl

/-- Cycles as a linear family of maps on the relation module. -/
@[stacks 05EE "linear map from cycles to relation-module maps"]
def cyclesToRelation :
    cycles f N →ₗ[R] (KoszulComplex.RelationModule f →ₗ[R] N) where
  toFun := cycleToRelation f N
  map_add' := cycleToRelation_add f N
  map_smul' := cycleToRelation_smul f N

/-- Evaluation on basis classes of the relation module defines a Koszul cycle. -/
theorem relationCycle_mem (g : KoszulComplex.RelationModule f →ₗ[R] N) :
    (fun i ↦ g ((KoszulComplex.relations f).mkQ (Pi.basisFun R (Fin n) i))) ∈
      cycles f N := by
  apply (mem_cycles_iff f N _).mpr
  intro i j
  have hmem : KoszulComplex.relationVector f (i, j) ∈ KoszulComplex.relations f := by
    rw [KoszulComplex.relations, KoszulComplex.relationMap, Module.range_piEquiv]
    exact Submodule.subset_span (Set.mem_range_self (i, j))
  have hzero : (KoszulComplex.relations f).mkQ
      (KoszulComplex.relationVector f (i, j)) = 0 := by
    simpa only [← LinearMap.mem_ker, Submodule.ker_mkQ] using hmem
  have h := congrArg g hzero
  simpa [KoszulComplex.relationVector, sub_eq_zero] using h

/-- The Koszul cycle reconstructed from a map on the relation module. -/
@[stacks 05EE "Koszul cycle reconstructed from a relation-module map"]
def relationCycle (g : KoszulComplex.RelationModule f →ₗ[R] N) : cycles f N :=
  ⟨fun i ↦ g ((KoszulComplex.relations f).mkQ (Pi.basisFun R (Fin n) i)),
    relationCycle_mem f N g⟩

/-- Reconstructing a cycle from relation-module maps preserves addition. -/
theorem relationCycle_add (g h : KoszulComplex.RelationModule f →ₗ[R] N) :
    relationCycle f N (g + h) = relationCycle f N g + relationCycle f N h := by
  rfl

/-- Reconstructing a cycle from relation-module maps preserves scalar multiplication. -/
theorem relationCycle_smul (a : R) (g : KoszulComplex.RelationModule f →ₗ[R] N) :
    relationCycle f N (a • g) = a • relationCycle f N g := by
  rfl

/-- Reconstruct a cycle linearly from a map on the relation module. -/
@[stacks 05EE "linear reconstruction of cycles from relation-module maps"]
def relationToCycles :
    (KoszulComplex.RelationModule f →ₗ[R] N) →ₗ[R] cycles f N where
  toFun := relationCycle f N
  map_add' := relationCycle_add f N
  map_smul' := relationCycle_smul f N

/-- Reconstructing a cycle and then its relation-module map is the identity. -/
theorem cyclesToRelation_comp_relationToCycles :
    (cyclesToRelation f N).comp (relationToCycles f N) = LinearMap.id := by
  apply LinearMap.ext
  intro g
  apply (KoszulComplex.relations f).linearMap_qext
  apply (Pi.basisFun R (Fin n)).ext
  intro i
  exact tupleHom_basis N _ i

/-- Passing to the relation module and then reading basis classes is the identity on cycles. -/
theorem relationToCycles_comp_cyclesToRelation :
    (relationToCycles f N).comp (cyclesToRelation f N) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  exact tupleHom_basis N (R := R) x i

/-- Maps from the relation module are canonically equivalent to degree-one Koszul cycles. -/
@[stacks 05EE "equivalence between relation-module maps and Koszul cycles"]
noncomputable def relationHomEquiv :
    (KoszulComplex.RelationModule f →ₗ[R] N) ≃ₗ[R] cycles f N :=
  LinearEquiv.ofLinearMap (relationToCycles f N) (cyclesToRelation f N)
    (relationToCycles_comp_cyclesToRelation f N)
    (cyclesToRelation_comp_relationToCycles f N)

/-- The map on the relation module remembers the cycle that induced it. -/
theorem cycleToRelation_injective : Function.Injective (cycleToRelation f N) :=
  (relationHomEquiv f N).symm.injective

/-- The quotient sequence `0 ⟶ I ⟶ R ⟶ R ⧸ I ⟶ 0` has zero composite. -/
theorem spanQuotient_comp_zero :
    (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))).toLinearMap.comp
      (Ideal.span (Set.range f)).subtype = 0 := by
  ext x
  exact eq_zero_iff_mem.mpr x.property

/-- The quotient sequence attached to the ideal generated by `f`. -/
@[stacks 05EE "quotient sequence for the ideal generated by a Koszul family"]
def spanQuotientSequence : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (Ideal.span (Set.range f)).subtype
    (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))).toLinearMap
    (spanQuotient_comp_zero f)

/-- The quotient sequence attached to the ideal generated by `f` is short exact. -/
theorem spanQuotientSequence_shortExact :
    (spanQuotientSequence f).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_
    (Ideal.span (Set.range f)).injective_subtype
    (Ideal.Quotient.mk_surjective (I := Ideal.span (Set.range f)))
  change ∀ x : R, Ideal.Quotient.mk (Ideal.span (Set.range f)) x = 0 ↔
    ∃ y : Ideal.span (Set.range f), (y : R) = x
  intro x
  rw [eq_zero_iff_mem]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- Evaluating a map from the generated ideal on the entries of `f` gives a cycle. -/
theorem spanHomCycle_mem (φ : Ideal.span (Set.range f) →ₗ[R] N) :
    (fun i ↦ φ ⟨f i, Ideal.subset_span ⟨i, rfl⟩⟩) ∈ cycles f N := by
  apply (mem_cycles_iff f N _).mpr
  intro i j
  rw [← map_smul, ← map_smul]
  congr 1
  apply Subtype.ext
  exact mul_comm _ _

/-- The cycle obtained by evaluating a map from the generated ideal on the entries of `f`. -/
@[stacks 05EE "cycle obtained from a map on the generated ideal"]
def spanHomCycle (φ : Ideal.span (Set.range f) →ₗ[R] N) : cycles f N :=
  ⟨fun i ↦ φ ⟨f i, Ideal.subset_span ⟨i, rfl⟩⟩, spanHomCycle_mem f N φ⟩

/-- Evaluation on the entries of `f` preserves addition. -/
theorem spanHomCycle_add (φ ψ : Ideal.span (Set.range f) →ₗ[R] N) :
    spanHomCycle f N (φ + ψ) = spanHomCycle f N φ + spanHomCycle f N ψ := rfl

/-- Evaluation on the entries of `f` preserves scalar multiplication. -/
theorem spanHomCycle_smul (a : R) (φ : Ideal.span (Set.range f) →ₗ[R] N) :
    spanHomCycle f N (a • φ) = a • spanHomCycle f N φ := rfl

/-- Evaluation on the entries of `f` as a linear map into the cycle module. -/
@[stacks 05EE "evaluation on generators as a map into Koszul cycles"]
def spanHomToCycles :
    (Ideal.span (Set.range f) →ₗ[R] N) →ₗ[R] cycles f N where
  toFun := spanHomCycle f N
  map_add' := spanHomCycle_add f N
  map_smul' := spanHomCycle_smul f N

/-- The scalar-action map `N ⟶ Hom_R(I, N)` for `I = Ideal.span (Set.range f)`. -/
@[stacks 05EE "scalar-action map into maps from the generated ideal"]
def spanToHom :
    N →ₗ[R] (Ideal.span (Set.range f) →ₗ[R] N) :=
  ((LinearMap.lsmul R N).comp (Ideal.span (Set.range f)).subtype).flip

/-- Evaluation on generators followed by the quotient of cycles by boundaries. -/
@[stacks 05EE "map from generated-ideal homomorphisms to the Koszul presentation"]
def spanHomToPresentation :
    (Ideal.span (Set.range f) →ₗ[R] N) →ₗ[R] Presentation f N :=
  (LinearMap.range (boundary f N)).mkQ.comp (spanHomToCycles f N)

/-- The kernel of the map to the cycle-boundary presentation consists exactly of scalar-action
maps. -/
theorem ker_spanHomToPresentation :
    LinearMap.ker (spanHomToPresentation f N) =
      LinearMap.range (spanToHom f N) := by
  ext φ
  change (LinearMap.range (boundary f N)).mkQ (spanHomToCycles f N φ) = 0 ↔
    ∃ x, spanToHom f N x = φ
  constructor
  · intro hφ
    have hx : spanHomToCycles f N φ ∈ LinearMap.range (boundary f N) := by
      simpa only [← LinearMap.mem_ker, Submodule.ker_mkQ] using hφ
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, ?_⟩
    apply LinearMap.ext
    rintro ⟨a, ha⟩
    refine Submodule.span_induction
      (p := fun a ha ↦ spanToHom f N x ⟨a, ha⟩ = φ ⟨a, ha⟩) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact congrArg (fun z : cycles f N ↦ z.val i) hx
    · change spanToHom f N x 0 = φ 0
      rw [map_zero, map_zero]
    · intro a b ha hb h₁ h₂
      change spanToHom f N x (⟨a, ha⟩ + ⟨b, hb⟩) = φ (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, map_add, h₁, h₂]
    · intro r a ha h
      change spanToHom f N x (r • ⟨a, ha⟩) = φ (r • ⟨a, ha⟩)
      rw [map_smul, map_smul, h]
  · rintro ⟨x, rfl⟩
    change (LinearMap.range (boundary f N)).mkQ (boundary f N x) = 0
    have hx : boundary f N x ∈ LinearMap.range (boundary f N) := ⟨x, rfl⟩
    simpa only [← LinearMap.mem_ker, Submodule.ker_mkQ] using hx

/-- The connecting map `Hom_R(I, N) ⟶ Ext¹_R(R ⧸ I, N)` for the quotient sequence. -/
@[stacks 05EE "connecting map from generated-ideal homomorphisms to Ext one"]
noncomputable def spanHomToExt :
    (Ideal.span (Set.range f) →ₗ[R] N) →ₗ[R]
      Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) (ModuleCat.of R N) 1 :=
  ((spanQuotientSequence_shortExact f).extClass.precompOfLinear
      R (ModuleCat.of R N) (Nat.add_zero 1)) ∘ₗ
    (((Ext.linearEquiv₀ :
        Ext (ModuleCat.of R (Ideal.span (Set.range f))) (ModuleCat.of R N) 0 ≃ₗ[R]
          (ModuleCat.of R (Ideal.span (Set.range f)) ⟶ ModuleCat.of R N)).symm.toLinearMap) ∘ₗ
      ((ModuleCat.homLinearEquiv :
          (ModuleCat.of R (Ideal.span (Set.range f)) ⟶ ModuleCat.of R N) ≃ₗ[R]
            (Ideal.span (Set.range f) →ₗ[R] N)).symm.toLinearMap))

/-- The connecting map for the generated-ideal quotient sequence is surjective. -/
theorem spanHomToExt_surjective : Function.Surjective (spanHomToExt f N) := by
  have hδ := @precomp_extClass_surjective_of_projective_X₂ R _ _ (ModuleCat.of R N)
    (spanQuotientSequence f) (spanQuotientSequence_shortExact f) 0
    (inferInstanceAs (Projective (ModuleCat.of R R)))
  exact hδ.comp ((Ext.linearEquiv₀ (R := R)).symm.surjective.comp
    ModuleCat.homLinearEquiv.symm.surjective)

/-- Scalar-action maps lie in the kernel of the connecting map. -/
theorem spanHomToExt_comp_spanToHom :
    spanHomToExt f N ∘ₗ spanToHom f N = 0 := by
  ext x
  let g : ModuleCat.of R R ⟶ ModuleCat.of R N :=
    ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight x)
  have hφ : ModuleCat.ofHom (spanToHom f N x) = (spanQuotientSequence f).f ≫ g := rfl
  change (spanQuotientSequence_shortExact f).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (spanToHom f N x))) (Nat.add_zero 1) = 0
  rw [hφ]
  calc
    _ = (spanQuotientSequence_shortExact f).extClass.comp
          ((Ext.mk₀ (spanQuotientSequence f).f).comp (Ext.mk₀ g) (zero_add 0))
          (Nat.add_zero 1) :=
      congrArg (fun e ↦ (spanQuotientSequence_shortExact f).extClass.comp e (Nat.add_zero 1))
        (Ext.mk₀_comp_mk₀ (spanQuotientSequence f).f g).symm
    _ = 0 := (spanQuotientSequence_shortExact f).extClass_comp_assoc (Ext.mk₀ g)

/-- The kernel of the connecting map consists exactly of scalar-action maps. -/
theorem ker_spanHomToExt :
    LinearMap.ker (spanHomToExt f N) = LinearMap.range (spanToHom f N) := by
  ext φ
  change spanHomToExt f N φ = 0 ↔ ∃ x, spanToHom f N x = φ
  constructor
  · intro hφ
    have hδ : (spanQuotientSequence_shortExact f).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom φ)) (Nat.add_zero 1) = 0 := hφ
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁
      (spanQuotientSequence_shortExact f) (ModuleCat.of R N)
      (Ext.mk₀ (ModuleCat.ofHom φ)) (Nat.add_zero 1) hδ
    let γ : ModuleCat.of R R ⟶ ModuleCat.of R N := Ext.linearEquiv₀ (R := R) g
    have hγ : (spanQuotientSequence f).f ≫ γ = ModuleCat.ofHom φ := by
      apply (Ext.linearEquiv₀ (R := R)).symm.injective
      change Ext.mk₀ ((spanQuotientSequence f).f ≫ γ) = Ext.mk₀ (ModuleCat.ofHom φ)
      calc
        _ = (Ext.mk₀ (spanQuotientSequence f).f).comp (Ext.mk₀ γ) (zero_add 0) :=
          (Ext.mk₀_comp_mk₀ (spanQuotientSequence f).f γ).symm
        _ = (Ext.mk₀ (spanQuotientSequence f).f).comp g (zero_add 0) :=
          congrArg (fun e ↦ (Ext.mk₀ (spanQuotientSequence f).f).comp e (zero_add 0))
            (Ext.mk₀_linearEquiv₀_apply (R := R) g)
        _ = _ := hg
    refine ⟨γ (1 : R), ?_⟩
    ext a
    change (a : R) • γ (1 : R) = φ a
    calc
      (a : R) • γ (1 : R) = γ (a : R) := by
        simpa only [smul_eq_mul, mul_one] using (γ.hom.map_smul (a : R) (1 : R)).symm
      _ = φ a := ConcreteCategory.congr_hom hγ a
  · rintro ⟨x, rfl⟩
    exact LinearMap.congr_fun (spanHomToExt_comp_spanToHom f N) x

/-- The connecting map and the cycle-presentation map have the same kernel. -/
theorem ker_spanHomToExt_le_ker_spanHomToPresentation :
    LinearMap.ker (spanHomToExt f N) ≤
      LinearMap.ker (spanHomToPresentation f N) := by
  rw [ker_spanHomToExt, ker_spanHomToPresentation]

/-- The map from the quotient of `Hom_R(I, N)` by the connecting-map kernel to degree-one
cohomology. -/
@[stacks 05EE "quotient-kernel comparison with first Koszul cohomology"]
noncomputable def kerToPresentation :
    ((Ideal.span (Set.range f) →ₗ[R] N) ⧸ LinearMap.ker (spanHomToExt f N)) →ₗ[R]
      Presentation f N :=
  (LinearMap.ker (spanHomToExt f N)).liftQ (spanHomToPresentation f N)
    (ker_spanHomToExt_le_ker_spanHomToPresentation f N)

/-- The canonical injection `Ext¹_R(R ⧸ I, N) ⟶ H₁(N, f)`, where the target is the `05EE`
degree-one cohomology object. -/
@[stacks 05EE "canonical injection from Ext one to first Koszul cohomology"]
noncomputable def extToPresentation :
    Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) (ModuleCat.of R N) 1 →ₗ[R]
      Presentation f N :=
  kerToPresentation f N ∘ₗ
    ((spanHomToExt f N).quotKerEquivOfSurjective
      (spanHomToExt_surjective f N)).symm.toLinearMap

/-- The map from `Ext¹` to the cycle-boundary presentation is characterized on representatives
coming from maps out of the generated ideal. -/
theorem extToPresentation_comp_spanHomToExt :
    extToPresentation f N ∘ₗ spanHomToExt f N = spanHomToPresentation f N := by
  ext φ
  simp [extToPresentation, kerToPresentation]

/-- The representative formula uniquely determines the map from `Ext¹` to the cycle-boundary
presentation.  This is the public independence API for the chosen inverse hidden in
`extToPresentation`. -/
theorem extToPresentation_unique
    (φ : Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) (ModuleCat.of R N) 1 →ₗ[R]
      Presentation f N)
    (hφ : φ ∘ₗ spanHomToExt f N = spanHomToPresentation f N) :
    φ = extToPresentation f N := by
  apply LinearMap.ext
  intro x
  obtain ⟨ψ, rfl⟩ := spanHomToExt_surjective f N x
  exact LinearMap.congr_fun (hφ.trans (extToPresentation_comp_spanHomToExt f N).symm) ψ

/-- The canonical map from `Ext¹_R(R ⧸ I, N)` to degree-one Koszul cohomology is injective. -/
theorem extToPresentation_injective :
    Function.Injective (extToPresentation f N) := by
  apply LinearMap.ker_eq_bot.mp
  rw [extToPresentation, LinearMap.ker_comp]
  have hker : LinearMap.ker (kerToPresentation f N) = ⊥ := by
    apply Submodule.ker_liftQ_eq_bot
    rw [ker_spanHomToPresentation, ker_spanHomToExt]
  rw [hker, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr
    ((spanHomToExt f N).quotKerEquivOfSurjective (spanHomToExt_surjective f N)).symm.injective

/-- The canonical map from `Ext¹_R(R ⧸ I, N)` to degree-one Koszul cohomology. -/
@[stacks 05EE "canonical map from Ext one to first Koszul cohomology"]
noncomputable def extTo :
    ModuleCat.of R
        (Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) (ModuleCat.of R N) 1) ⟶
      obj f N :=
  ModuleCat.ofHom (extToPresentation f N) ≫ (presentationIso f N).inv

end KoszulComplex.Cohomology.H1
