/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Defs.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import ReasLib.Analysis.Convex.Cone.Span

/-!
# Cones and convex cones

The predicates in this module describe cones, salience and solidity. On real
coordinate spaces, a convex cone is equivalently a set closed under addition and
positive scaling. Intersections preserve this property, and a cone containing zero
is closed under nonnegative scaling.

For a convex cone containing zero, differences of cone elements give both the
linear and affine spans. The intersection with its negative is its largest linear
subspace. The convex join of two cones containing zero is their Minkowski sum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 2.
-/

@[expose] public section

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/-- A subset of a type with a real scalar action is a cone when it is closed under
multiplication by nonnegative real scalars. -/
public def IsCone (S : Set E) : Prop :=
  ∀ ⦃a : NNReal⦄ ⦃x : E⦄, x ∈ S → a • x ∈ S

/-- A set is a cone exactly when every nonnegative real scalar multiple of each of its points
remains in the set. -/
public theorem isCone_iff_smul_mem :
    IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S := by
  constructor
  · intro hS a ha x hx
    change ((⟨a, ha⟩ : NNReal) • x) ∈ S
    exact hS hx
  · intro hS
    rintro ⟨a, ha⟩ x hx
    simpa [NNReal.smul_def] using! hS ha hx

/-- A cone defines a subaction of the nonnegative real scalars with the same underlying set. -/
public def IsCone.toSubMulAction (hS : IsCone S) : SubMulAction NNReal E where
  carrier := S
  smul_mem' := fun _ _ hx ↦ hS hx

/-- Membership in the subaction associated to a cone is membership in the original set. -/
@[simp] public theorem mem_toSubMulAction (hS : IsCone S) {x : E} :
    x ∈ hS.toSubMulAction ↔ x ∈ S :=
  Iff.rfl


namespace PointedCone

/-- A pointed cone is closed under multiplication by nonnegative real scalars. -/
theorem isCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) : IsCone (K : Set E) := by
  intro a x hx
  exact K.smul_mem (by positivity) hx

end PointedCone

namespace Set

open scoped Pointwise

section

variable {E : Type u} [AddGroup E]

/-- A set in an additive group is salient when its intersection with its negative is contained
in `{0}`. -/
def IsSalient (K : Set E) : Prop :=
  K ∩ -K ⊆ ({0} : Set E)

/-- A set is salient exactly when its intersection with its negative is contained in `{0}`. -/
theorem isSalient_iff {K : Set E} :
    IsSalient K ↔ K ∩ -K ⊆ ({0} : Set E) := by
  rfl

end

section

variable {E : Type u} [TopologicalSpace E]

/-- A set in a topological space is solid when its interior is nonempty. -/
def IsSolidCone (K : Set E) : Prop :=
  (interior K).Nonempty

/-- A set is a solid cone exactly when its interior is nonempty. -/
theorem isSolidCone_iff {K : Set E} :
    IsSolidCone K ↔ (interior K).Nonempty := by
  rfl

end

end Set

/-- A subset `K` of `Real^n` is a cone if it is closed under positive
scalar multiplication, i.e. `λ • x ∈ K` when `x ∈ K` and `λ > 0`. -/
def IsConeSet (n : Nat) (K : Set (Fin n → Real)) : Prop :=
  ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K

/-- A convex cone is a cone which is also a convex set. -/
def IsConvexCone (n : Nat) (K : Set (Fin n → Real)) : Prop :=
  IsConeSet n K ∧ Convex Real K

/-- The intersection of cone sets is a cone. -/
lemma IsConeSet_iInter_family {ι : Sort*} (n : Nat) (K : ι → Set (Fin n → Real))
    (hK : ∀ i, IsConeSet n (K i)) : IsConeSet n (⋂ i, K i) := by
  intro x hx t ht
  have hx' : ∀ i, x ∈ K i := by
    simpa using hx
  have htx : ∀ i, t • x ∈ K i := fun i => hK i x (hx' i) t ht
  simpa using htx

/-- The intersection of an arbitrary collection of convex cones is a convex cone. -/
theorem convexCone_iInter_family {ι : Sort*} (n : Nat) (K : ι → Set (Fin n → Real))
    (hK : ∀ i, IsConvexCone n (K i)) : IsConvexCone n (⋂ i, K i) := by
  refine ⟨?_, ?_⟩
  · exact IsConeSet_iInter_family (n:=n) (K:=K) (fun i => (hK i).1)
  · exact convex_iInter (fun i => (hK i).2)

/-- A convex cone is closed under addition. -/
lemma isConvexCone_add_closed (n : Nat) (K : Set (Fin n → Real)) :
    IsConvexCone n K → ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
  intro hK x hx y hy
  rcases hK with ⟨hcone, hconvex⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := convex_iff_forall_pos.mp hconvex hx hy hhalf hhalf hsum
  have htwo := hcone _ hmid 2 (by norm_num)
  have hcoeff : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simpa only [smul_add, smul_smul, hcoeff, one_smul] using htwo

/-- Positive scalar closure and add-closure give two-point positive combinations. -/
private lemma pos_combo_mem_of_add_closed_and_pos_smul_closed (n : Nat) (K : Set (Fin n → Real))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K) :
    ∀ x ∈ K, ∀ y ∈ K, ∀ a b : Real, 0 < a → 0 < b → a + b = 1 → a • x + b • y ∈ K := by
  intro x hx y hy a b ha hb hab
  have hx' : a • x ∈ K := hsmul x hx a ha
  have hy' : b • y ∈ K := hsmul y hy b hb
  exact hadd (a • x) hx' (b • y) hy'

/-- Add-closure and positive scalar closure imply convexity. -/
private lemma convex_of_add_closed_and_pos_smul_closed (n : Nat) (K : Set (Fin n → Real))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K) :
    Convex Real K := by
  refine (convex_iff_forall_pos).2 ?_
  intro x hx y hy a b ha hb hab
  exact
    pos_combo_mem_of_add_closed_and_pos_smul_closed n K hadd hsmul x hx y hy a b ha hb hab

/-- A subset of `Real^n` is a convex cone if and only if it is closed under
addition and positive scalar multiplication. -/
theorem isConvexCone_iff_add_closed_and_pos_smul_closed (n : Nat) (K : Set (Fin n → Real)) :
    IsConvexCone n K ↔
      (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧
        (∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K) := by
  constructor
  · intro hK
    refine ⟨?_, ?_⟩
    · exact isConvexCone_add_closed n K hK
    · intro x hx t ht
      exact hK.1 x hx t ht
  · rintro ⟨hadd, hsmul⟩
    refine ⟨?_, ?_⟩
    · exact hsmul
    · exact convex_of_add_closed_and_pos_smul_closed n K hadd hsmul

/-- A set closed under positive real scaling and convex combinations defines a convex cone
with that set as its carrier. -/
def IsConvexCone.toConvexCone {n : Nat} {K : Set (Fin n → ℝ)} (hK : IsConvexCone n K) :
    ConvexCone ℝ (Fin n → ℝ) where
  carrier := K
  smul_mem' := fun _ ht _ hx => hK.1 _ hx _ ht
  add_mem' := fun _ hx _ hy => isConvexCone_add_closed n K hK _ hx _ hy

/-- Membership in the convex cone associated with a set is membership in that set. -/
@[simp] theorem IsConvexCone.mem_toConvexCone {n : Nat} {K : Set (Fin n → ℝ)}
    (hK : IsConvexCone n K) {x : Fin n → ℝ} : x ∈ hK.toConvexCone ↔ x ∈ K :=
  Iff.rfl

/-- Let `K` be a convex cone containing `0`. Then the smallest subspace containing
`K` is the set of differences `{x - y | x ∈ K, y ∈ K}`, which coincides with `aff K`, and the
largest subspace contained in `K` is `(-K) ∩ K`. -/
theorem IsConvexCone.span_eq_differences_and_exists_greatest_submodule (n : Nat) (K : Set (Fin n → Real))
    (hK : IsConvexCone n K) (h0 : (0 : Fin n → Real) ∈ K) :
    (Submodule.span Real K : Set (Fin n → Real)) =
        {z : Fin n → Real | ∃ x ∈ K, ∃ y ∈ K, z = x - y} ∧
      (Submodule.span Real K : Set (Fin n → Real)) = (affineSpan Real K : Set (Fin n → Real)) ∧
      (∃ S : Submodule Real (Fin n → Real),
        (S : Set (Fin n → Real)) ⊆ K ∧
          (∀ T : Submodule Real (Fin n → Real), (T : Set (Fin n → Real)) ⊆ K → T ≤ S) ∧
          (S : Set (Fin n → Real)) = {x : Fin n → Real | x ∈ K ∧ -x ∈ K}) := by
  have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K :=
    isConvexCone_add_closed n K hK
  have hsmul_nonneg : ∀ x ∈ K, ∀ t : Real, 0 ≤ t → t • x ∈ K := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0
      simpa using h0
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact hK.1 x hx t htpos
  have hspan_eq :
      (Submodule.span Real K : Set (Fin n → Real)) =
        {z : Fin n → Real | ∃ x ∈ K, ∃ y ∈ K, z = x - y} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      refine
        Submodule.span_induction
          (p:=fun z _ => ∃ x ∈ K, ∃ y ∈ K, z = x - y) ?_ ?_ ?_ ?_ hz
      · intro x hx
        exact ⟨x, hx, 0, h0, by simp⟩
      · exact ⟨0, h0, 0, h0, by simp⟩
      · intro x y hx hy hxrep hyrep
        rcases hxrep with ⟨x1, hx1, x2, hx2, rfl⟩
        rcases hyrep with ⟨y1, hy1, y2, hy2, rfl⟩
        refine ⟨x1 + y1, hadd _ hx1 _ hy1, x2 + y2, hadd _ hx2 _ hy2, ?_⟩
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      · intro a x hx hxrep
        rcases hxrep with ⟨x1, hx1, x2, hx2, rfl⟩
        by_cases ha : 0 ≤ a
        · refine ⟨a • x1, hsmul_nonneg _ hx1 _ ha, a • x2, hsmul_nonneg _ hx2 _ ha, ?_⟩
          simp [smul_sub]
        · have ha' : 0 ≤ -a := neg_nonneg.mpr (le_of_not_ge ha)
          refine
            ⟨(-a) • x2, hsmul_nonneg _ hx2 _ ha', (-a) • x1, hsmul_nonneg _ hx1 _ ha', ?_⟩
          calc
            a • (x1 - x2) = a • x1 - a • x2 := by simp [smul_sub]
            _ = (-a) • x2 - (-a) • x1 := by
              simp [sub_eq_add_neg, add_comm, neg_smul]
    · intro z hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      exact
        Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hspan_affine :
      (Submodule.span Real K : Set (Fin n → Real)) = (affineSpan Real K : Set (Fin n → Real)) := by
    exact congrArg (fun A : AffineSubspace ℝ (Fin n → ℝ) ↦ (A : Set (Fin n → ℝ)))
      (affineSpan_eq_span_of_zero_mem (mem_affineSpan ℝ h0)).symm
  let P := hK.toConvexCone.toPointedCone h0
  refine ⟨hspan_eq, hspan_affine, P.lineal, ?_, ?_, ?_⟩
  · exact P.lineal_le
  · intro T hT
    exact (PointedCone.gc_ofSubmodule_lineal T P).mp hT
  · ext x
    exact PointedCone.mem_lineal

/-- Every linear subspace of `Real^n` is a convex cone. -/
theorem Submodule.isConvexCone (n : Nat) (S : Submodule Real (Fin n → Real)) :
    IsConvexCone n (S : Set (Fin n → Real)) := by
  exact (isConvexCone_iff_add_closed_and_pos_smul_closed n _).2
    ⟨fun _ hx _ hy => S.add_mem hx hy, fun _ hx t _ => S.smul_mem t hx⟩

section
variable {F : Type*}
open scoped Pointwise
/-- Unpack the inclusion `r • K ⊆ K` into pointwise closure under scaling. -/
private lemma smul_mem_of_smul_subset [SMul ℝ F] {K : Set F}
    (hK : ∀ {r : Real}, 0 < r → r • K ⊆ K) {r : Real} (hr : 0 < r)
    {x : F} (hx : x ∈ K) : r • x ∈ K := by
  exact hK hr (Set.smul_mem_smul_set (a := r) (s := K) hx)

/-- Unpack the inclusion `K + K ⊆ K` into pointwise closure under addition. -/
private lemma add_mem_of_add_subset [AddCommMonoid F] {K : Set F}
    (hK : K + K ⊆ K) {x y : F} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := by
  apply hK
  exact (Set.mem_add).2 ⟨x, hx, y, hy, rfl⟩

variable [AddCommMonoid F] [SMul ℝ F]

/-- A set is the carrier of a convex cone exactly when it is closed under positive real scaling and addition. -/
theorem ConvexCone.exists_coe_eq_iff_smul_subset_add_subset (K : Set F) :
    (∃ C : ConvexCone Real F, (C : Set F) = K) ↔
      (∀ {r : Real}, 0 < r → r • K ⊆ K) ∧ K + K ⊆ K := by
  constructor
  · rintro ⟨C, rfl⟩
    constructor
    · intro r hr x hx
      rcases (Set.mem_smul_set.mp hx) with ⟨y, hy, rfl⟩
      exact C.smul_mem hr hy
    · intro x hx
      rcases (Set.mem_add).1 hx with ⟨x1, hx1, x2, hx2, rfl⟩
      exact C.add_mem hx1 hx2
  · rintro ⟨hsmul, hadd⟩
    refine ⟨ConvexCone.mk K ?_ ?_, rfl⟩
    · intro r hr x hx
      exact smul_mem_of_smul_subset (K := K) hsmul hr hx
    · intro x hx y hy
      exact add_mem_of_add_subset (K := K) hadd hx hy
end

namespace ConvexCone

open scoped Pointwise

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

/-- A convex cone containing zero is closed under nonnegative real scaling. -/
theorem smul_mem_of_nonneg (K : ConvexCone ℝ F) (h0 : 0 ∈ K)
    {r : ℝ} (hr : 0 ≤ r) {x : F} (hx : x ∈ K) : r • x ∈ K :=
  (K.mem_toPointedCone h0 _).mp
    ((K.toPointedCone h0).smul_mem hr ((K.mem_toPointedCone h0 x).mpr hx))

/-- The convex join of the carriers of two convex cones containing zero is their
Minkowski sum. -/
theorem convexJoin_eq_add (K1 K2 : ConvexCone ℝ F) (h0K1 : 0 ∈ K1) (h0K2 : 0 ∈ K2) :
    convexJoin ℝ (K1 : Set F) (K2 : Set F) = (K1 : Set F) + (K2 : Set F) := by
  ext x
  rw [mem_convexJoin, Set.mem_add]
  constructor
  · rintro ⟨x1, hx1, x2, hx2, a, b, ha, hb, -, rfl⟩
    exact ⟨_, K1.smul_mem_of_nonneg h0K1 ha hx1, _, K2.smul_mem_of_nonneg h0K2 hb hx2, rfl⟩
  · rintro ⟨x1, hx1, x2, hx2, rfl⟩
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmul : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    refine ⟨(2 : ℝ) • x1, K1.smul_mem htwo hx1, (2 : ℝ) • x2, K2.smul_mem htwo hx2,
      1 / 2, 1 / 2, hhalf, hhalf, hsum, ?_⟩
    simp only [smul_smul, hmul, one_smul]

end ConvexCone

section

open scoped Pointwise

/-- Multiplication by a positive real scalar preserves the carrier of a convex cone. -/
theorem ConvexCone.pos_smul_coe_eq_self {F : Type*} [AddCommMonoid F] [MulAction ℝ F]
    (K : ConvexCone ℝ F) (r : ℝ) (hr : 0 < r) : r • (K : Set F) = (K : Set F) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact K.smul_mem hr hy
  · intro hx
    exact ⟨r⁻¹ • x, K.smul_mem (inv_pos.mpr hr) hx, by
      change r • (r⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩

/-- A convex set closed under positive real scalar multiplication defines a convex cone
with that set as its carrier. -/
def Convex.toConvexConeOfPosSMul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {C : Set F} (hC : Convex ℝ C) (hsmul : ∀ r : ℝ, 0 < r → r • C ⊆ C) :
    ConvexCone ℝ F where
  carrier := C
  smul_mem' := fun r hr _ hx => hsmul r hr (Set.smul_mem_smul_set hx)
  add_mem' := by
    intro x hx y hy
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
      hC hx hy (by norm_num) (by norm_num) (by norm_num)
    have hscaled : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ C :=
      hsmul 2 (by norm_num) (Set.smul_mem_smul_set hmid)
    have hcoeff : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    simpa only [smul_add, smul_smul, hcoeff, one_smul] using hscaled

/-- The convex cone built from positive-scaling closure has the original set as its carrier. -/
@[simp] theorem Convex.coe_toConvexConeOfPosSMul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {C : Set F} (hC : Convex ℝ C) (hsmul : ∀ r : ℝ, 0 < r → r • C ⊆ C) :
    (hC.toConvexConeOfPosSMul hsmul : Set F) = C := rfl

/-- A convex set invariant under every positive real dilation is the carrier of a convex cone. -/
theorem Convex.exists_convexCone_of_pos_smul_eq {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (C : Set F) (hC : Convex ℝ C) (hsmul : ∀ r : ℝ, 0 < r → r • C = C) :
    ∃ K : ConvexCone ℝ F, (K : Set F) = C :=
  ⟨hC.toConvexConeOfPosSMul (fun r hr => (hsmul r hr).subset),
    hC.coe_toConvexConeOfPosSMul _⟩

end
