module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Defs.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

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
    simpa [Set.insert_eq_of_mem h0] using
      (affineSpan_insert_zero (k := Real) K).symm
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


open scoped Pointwise

namespace ConvexCone

/-- The linear span of a nonempty convex cone consists of differences of two elements of the
cone. -/
theorem coe_span_eq_sub_self {R M : Type*} [Ring R] [LinearOrder R] [AddLeftStrictMono R]
    [AddCommGroup M] [Module R M] (K : ConvexCone R M) (hK : (K : Set M).Nonempty) :
    (Submodule.span R (K : Set M) : Set M) = (K : Set M) - (K : Set M) := by
  obtain ⟨k, hk⟩ := hK
  ext x
  constructor
  · intro hx
    -- Build a difference representation by induction over the span of the cone.
    refine Submodule.span_induction (p := fun z _ => z ∈ (K : Set M) - (K : Set M))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Set.mem_sub.mpr ⟨y + k, K.add_mem hy hk, k, hk, add_sub_cancel_right y k⟩
    · exact Set.mem_sub.mpr ⟨k, hk, k, hk, sub_self k⟩
    · intro y z _ _ hy hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hy
      obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_sub.mp hz
      exact Set.mem_sub.mpr
        ⟨a + c, K.add_mem ha hc, b + d, K.add_mem hb hd, add_sub_add_comm ..⟩
    · intro r y _ hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hy
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · refine Set.mem_sub.mpr
          ⟨(-r) • b, K.smul_mem (neg_pos.mpr hr) hb, (-r) • a, K.smul_mem (neg_pos.mpr hr) ha, ?_⟩
        rw [neg_smul, neg_smul, neg_sub_neg, smul_sub]
      · exact Set.mem_sub.mpr ⟨k, hk, k, hk, (sub_self k).trans (zero_smul R (a - b)).symm⟩
      · exact Set.mem_sub.mpr
          ⟨r • a, K.smul_mem hr ha, r • b, K.smul_mem hr hb, (smul_sub r a b).symm⟩
  · intro hx
    -- The span contains both cone elements and is closed under subtraction.
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
    exact (Submodule.span R (K : Set M)).sub_mem (Submodule.subset_span ha)
      (Submodule.subset_span hb)

end ConvexCone

namespace Convex

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The cone generated by a convex set lies in its linear span. -/
lemma toCone_subset_span {C : Set E} (hC_convex : Convex ℝ C) :
    ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) ⊆ (Submodule.span ℝ C : Set E) := by
  intro x hx
  -- Unpack cone membership into a positive scalar multiple of a point of `C`.
  rcases (hC_convex.mem_toCone).mp hx with ⟨c, hc, y, hy, rfl⟩
  -- The span contains `C` and is closed under scalar multiplication.
  exact (Submodule.span ℝ C).smul_mem c (Submodule.subset_span hy)

/-- Negating the cone over `C` produces the cone over `-C`. -/
lemma neg_toCone {C : Set E} (hC_convex : Convex ℝ C) :
    -(((hC_convex.toCone C : ConvexCone ℝ E) : Set E)) =
      ((hC_convex.neg.toCone (-C) : ConvexCone ℝ E) : Set E) := by
  ext x
  constructor
  · intro hx
    -- Rewrite membership in the negated cone as cone membership for `-x`.
    have hnegx : -x ∈ ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) := by
      rwa [Set.mem_neg] at hx
    rcases (hC_convex.mem_toCone).mp hnegx with ⟨c, hc, y, hy, hyx⟩
    have hneg_mem : -y ∈ -C := by
      rw [Set.mem_neg]
      simpa
    have hx_repr : c • (-y) = x := by
      calc
        c • (-y) = -(c • y) := by rw [smul_neg]
        _ = -(-x) := by rw [hyx]
        _ = x := by rw [neg_neg]
    exact (hC_convex.neg.mem_toCone).mpr ⟨c, hc, -y, hneg_mem, hx_repr⟩
  · intro hx
    -- Reverse the previous argument to recover membership in the negated original cone.
    rcases (hC_convex.neg.mem_toCone).mp hx with ⟨c, hc, y, hy, hyx⟩
    have hy_mem : -y ∈ C := by
      rw [Set.mem_neg] at hy
      simpa using hy
    have hnegx : -x ∈ ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) := by
      have hx_repr : c • (-y) = -x := by
        calc
          c • (-y) = -(c • y) := by rw [smul_neg]
          _ = -x := by rw [hyx]
      exact (hC_convex.mem_toCone).mpr ⟨c, hc, -y, hy_mem, hx_repr⟩
    rw [Set.mem_neg]
    exact hnegx

/-- If `C = -C`, then the cone generated by `C` is stable under
negation. -/
lemma neg_toCone_of_eq_neg {C : Set E} (hC_convex : Convex ℝ C)
    (hC_symmetric : C = -C) :
    -(((hC_convex.toCone C : ConvexCone ℝ E) : Set E)) =
      (((hC_convex.toCone C : ConvexCone ℝ E) : Set E)) := by
  ext x
  constructor
  · intro hx
    -- Pass through the cone over `-C` and rewrite the base set using symmetry.
    have hx_neg : x ∈ ((hC_convex.neg.toCone (-C) : ConvexCone ℝ E) : Set E) := by
      rw [← neg_toCone hC_convex]
      exact hx
    rcases (hC_convex.neg.mem_toCone).mp hx_neg with ⟨c, hc, y, hy, hyx⟩
    have hyC : y ∈ C := by
      rw [hC_symmetric]
      exact hy
    exact (hC_convex.mem_toCone).mpr ⟨c, hc, y, hyC, hyx⟩
  · intro hx
    -- The same rewrite puts every cone element into the negated cone.
    have hx_neg : x ∈ ((hC_convex.neg.toCone (-C) : ConvexCone ℝ E) : Set E) := by
      rcases (hC_convex.mem_toCone).mp hx with ⟨c, hc, y, hy, hyx⟩
      have hyNeg : y ∈ -C := by
        rw [← hC_symmetric]
        exact hy
      exact (hC_convex.neg.mem_toCone).mpr ⟨c, hc, y, hyNeg, hyx⟩
    rw [neg_toCone hC_convex]
    exact hx_neg

/-- For a nonempty convex subset `C` of a real vector space, its linear span
coincides with the difference of the cone generated by `C` with itself. -/
theorem coe_span_eq_toCone_sub_toCone {C : Set E} (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C) :
    ((Submodule.span ℝ C : Submodule ℝ E) : Set E) =
      ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) -
        ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) := by
  -- The generators and their cone lie in the same linear span.
  have hspan : Submodule.span ℝ C =
      Submodule.span ℝ (hC_convex.toCone C : Set E) :=
    le_antisymm (Submodule.span_mono hC_convex.subset_toCone)
      (Submodule.span_le.mpr hC_convex.toCone_subset_span)
  obtain ⟨x, hx⟩ := hC_nonempty
  rw [hspan]
  exact (hC_convex.toCone C).coe_span_eq_sub_self ⟨x, hC_convex.subset_toCone hx⟩

/-- For a convex subset `C` of a real vector space, the difference of the
cone generated by `C` with itself equals the sum of that cone and the cone generated by `-C`. -/
theorem toCone_sub_toCone_eq_add_toCone_neg {C : Set E} (hC_convex : Convex ℝ C) :
    ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) -
        ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) =
      ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) +
        ((hC_convex.neg.toCone (-C) : ConvexCone ℝ E) : Set E) := by
  ext x
  constructor
  · intro hx
    -- Express subtraction as addition with a point of the negated cone.
    rcases Set.mem_sub.mp hx with ⟨u, hu, v, hv, huv⟩
    have hnegv : -v ∈ ((hC_convex.neg.toCone (-C) : ConvexCone ℝ E) : Set E) := by
      rw [← neg_toCone hC_convex]
      rw [Set.mem_neg]
      simpa using hv
    refine Set.mem_add.mpr ?_
    refine ⟨u, hu, -v, hnegv, ?_⟩
    calc
      u + -v = u - v := by rw [sub_eq_add_neg]
      _ = x := huv
  · intro hx
    -- Convert the second summand back to the negated original cone.
    rcases Set.mem_add.mp hx with ⟨u, hu, v, hv, huv⟩
    have hv_neg : v ∈ -(((hC_convex.toCone C : ConvexCone ℝ E) : Set E)) := by
      rw [neg_toCone hC_convex]
      exact hv
    have hnegv : -v ∈ ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) := by
      rwa [Set.mem_neg] at hv_neg
    refine Set.mem_sub.mpr ?_
    refine ⟨u, hu, -v, hnegv, ?_⟩
    calc
      u - (-v) = u + v := by rw [sub_eq_add_neg, neg_neg]
      _ = x := huv

end Convex

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- If a nonempty convex subset `C` of a real vector space satisfies
`C = -C`, then its linear span is exactly the cone generated by `C`. -/
theorem span_eq_cone_of_eq_neg {C : Set E} (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C)
    (hC_symmetric : C = -C) :
    ((Submodule.span ℝ C : Submodule ℝ E) : Set E) =
      ((hC_convex.toCone C : ConvexCone ℝ E) : Set E) := by
  let K : ConvexCone ℝ E := hC_convex.toCone C
  -- The cone is closed under negation by symmetry, so its self-difference equals the cone.
  rw [Convex.coe_span_eq_toCone_sub_toCone hC_nonempty hC_convex]
  ext x
  constructor
  · intro hx
    rcases Set.mem_sub.mp hx with ⟨u, hu, v, hv, huv⟩
    have hv_neg : -v ∈ (K : Set E) := by
      have hv_mem_neg : v ∈ -((K : Set E)) := by
        rw [Convex.neg_toCone_of_eq_neg hC_convex hC_symmetric]
        exact hv
      rwa [Set.mem_neg] at hv_mem_neg
    have hsum : u + -v ∈ (K : Set E) := K.add_mem hu hv_neg
    rw [← huv]
    simpa [sub_eq_add_neg] using hsum
  · intro hx
    -- Every cone element is `(2 • x) - x`, with both witnesses still in the cone.
    have h2x : (2 : ℝ) • x ∈ (K : Set E) := K.smul_mem (by norm_num) hx
    refine Set.mem_sub.mpr ?_
    refine ⟨(2 : ℝ) • x, h2x, x, hx, ?_⟩
    simp [two_smul]

/-- The convex-cone hull of a nonempty convex set symmetric about the origin
equals its linear span as a set. -/
theorem ConvexCone.coe_hull_eq_span_of_eq_neg {C : Set E} (hC_nonempty : C.Nonempty)
    (hC_convex : Convex ℝ C) (hC_symmetric : C = -C) :
    (ConvexCone.hull ℝ C : Set E) = (Submodule.span ℝ C : Set E) := by
  have hhull : (ConvexCone.hull ℝ C : Set E) = (hC_convex.toCone C : Set E) :=
    congrArg (fun K : ConvexCone ℝ E => (K : Set E)) hC_convex.toCone_eq_sInf.symm
  exact hhull.trans (span_eq_cone_of_eq_neg hC_nonempty hC_convex hC_symmetric).symm

end
