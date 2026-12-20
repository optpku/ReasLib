/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RelativeInterior
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Analysis.Convex.Cone.Span
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparing interiors of convex sets

For finite-dimensional convex sets, the cone-defined relative interior agrees
with the interior in the affine span, the strong relative interior, and the
quasirelative interior. It is nonempty for nonempty convex sets, has the same
closure as the set, and is unchanged by taking the closure of the set.
It commutes with binary intersections when the relative interiors meet.

In a real inner product space, a convex set with nonempty ordinary interior
has the same ordinary interior, algebraic core, relative interior, strong
relative interior, and quasirelative interior.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

open AffineSubspace Set Topology
open scoped Pointwise

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real submodule equals its cone-defined relative interior. -/
theorem Submodule.relativeInterior_eq_self (V : Submodule ℝ E) :
    ri (V : Set E) = (V : Set E) := by
  ext x
  constructor
  · exact fun hx ↦ (Set.mem_relativeInterior_iff.mp hx).1
  · intro hx
    have hsub : (V : Set E) - ({x} : Set E) = (V : Set E) := by
      ext y
      constructor
      · rintro ⟨z, hz, w, hw, rfl⟩
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact V.sub_mem hz hx
      · intro hy
        exact Set.mem_sub.mpr ⟨y + x, V.add_mem hy hx, x, by simp, add_sub_cancel_right y x⟩
    exact Set.mem_relativeInterior_iff.mpr
      ⟨hx, by rw [hsub, Set.cone_def, ConvexCone.coe_hull_submodule, Submodule.span_eq]⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] {C : Set E}

/-- The preimage under addition by `x` is the translate obtained by subtracting `{x}`. -/
private theorem preimage_addLeft_eq_sub_singleton (C : Set E) (x : E) :
    (Homeomorph.addLeft x) ⁻¹' C = C - ({x} : Set E) := by
  ext y
  constructor
  · intro hy
    refine Set.mem_sub.mpr ?_
    refine ⟨x + y, hy, x, by simp, ?_⟩
    simp [sub_eq_add_neg, add_assoc]
  · rintro ⟨u, hu, v, hv, huv⟩
    have huv' : u = v + y := by
      simpa [sub_eq_add_neg, add_assoc] using congrArg (fun z => v + z) huv
    rcases Set.mem_singleton_iff.mp hv with rfl
    simpa [huv'] using hu

variable [NormedSpace ℝ E]

/-- For a convex set with nonempty interior, the origin is interior exactly when the convex-cone
hull is the whole space. -/
private theorem zero_mem_interior_iff_hull_eq_univ (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) : (0 : E) ∈ interior C ↔ cone C = univ := by
  constructor
  · intro h
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    apply Set.eq_univ_of_forall
    intro y
    let t : ℝ := ε / (1 + ‖y‖)
    have ht : 0 < t := by dsimp [t]; positivity
    have hn : ‖t • y‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hy : t • y ∈ C := hb (by simpa [Metric.mem_ball, dist_eq_norm] using hn)
    exact (ConvexCone.mem_hull_of_convex hC).2
      ⟨t⁻¹, inv_pos.mpr ht, t • y, hy, by
        change t⁻¹ • (t • y) = y
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
  · intro h
    obtain ⟨z, hz⟩ := hne
    have hn : -z ∈ cone C := by simp [h]
    obtain ⟨c, hc, y, hy, hcy⟩ := (ConvexCone.mem_hull_of_convex hC).1 hn
    change c • y = -z at hcy
    have hden : 0 < c + 1 := by linarith
    have hab : c / (c + 1) + 1 / (c + 1) = (1 : ℝ) := by field_simp
    have hmem := hC.combo_self_interior_mem_interior hy hz
      (show 0 ≤ c / (c + 1) by positivity) (show 0 < 1 / (c + 1) by positivity) hab
    have hzero : (c / (c + 1)) • y + (1 / (c + 1)) • z = (0 : E) := by
      rw [div_eq_inv_mul, ← smul_smul, one_div, ← smul_add, hcy, neg_add_cancel, smul_zero]
    exact hzero ▸ hmem

/-- For a convex set with nonempty interior, a point is interior exactly when the convex-cone
hull of its translate to the origin is the whole space. -/
private theorem mem_interior_iff_hull_translate_eq_univ (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (x : E) :
    x ∈ interior C ↔ cone (C - ({x} : Set E)) = univ := by
  let e := Homeomorph.addLeft x
  have he : e ⁻¹' C = C - ({x} : Set E) := preimage_addLeft_eq_sub_singleton C x
  have hc : Convex ℝ (e ⁻¹' C) := by
    simpa [e, add_comm] using hC.translate_preimage_right x
  have hp : (interior (e ⁻¹' C)).Nonempty := by
    rw [← e.preimage_interior]
    obtain ⟨z, hz⟩ := hne
    exact ⟨e.symm z, by simpa using hz⟩
  rw [← he, ← zero_mem_interior_iff_hull_eq_univ hc hp, ← e.preimage_interior]
  simp [e]

/-- Translating a set with nonempty interior by one of its points gives a set with full linear
span. -/
private theorem span_translate_eq_top_of_nonempty_interior
    (hne : (interior C).Nonempty) {x : E} (hx : x ∈ C) :
    Submodule.span ℝ (C - ({x} : Set E)) = ⊤ := by
  have ha : _root_.affineSpan ℝ C = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hne).ge.trans
      (affineSpan_mono ℝ interior_subset))
  calc
    Submodule.span ℝ (C - ({x} : Set E)) = vectorSpan ℝ C := by
      simpa [vsub_eq_sub] using (vectorSpan_eq_span_vsub_set_right (k := ℝ) hx).symm
    _ = ⊤ := by rw [← direction_affineSpan, ha]; simp

end

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For a convex set in a finite-dimensional real normed space, its cone-defined relative
interior is its interior relative to its affine span. -/
theorem Convex.relativeInterior_eq_intrinsicInterior {C : Set H} [FiniteDimensional ℝ H]
    (hC : Convex ℝ C) :
    ri C = _root_.intrinsicInterior ℝ C := by
  ext x
  have hc : Convex ℝ (C - ({x} : Set H)) := by
    simpa [sub_eq_add_neg, add_comm] using hC.translate (-x)
  have htranslate (y : H) : y ∈ C - ({x} : Set H) ↔ y + x ∈ C := by
    rw [← preimage_addLeft_eq_sub_singleton]
    simp [add_comm]
  constructor
  · intro hx
    obtain ⟨hxC, hh⟩ := Set.mem_relativeInterior_iff.mp hx
    apply (hC.mem_intrinsicInterior_iff_forall_exists_lineMap_mem ⟨x, hxC⟩).mpr
    intro y hy
    have hneg : x - y ∈ cone (C - ({x} : Set H)) := by
      rw [hh]
      have hm := Submodule.subset_span (R := ℝ) ((htranslate (y - x)).2 (by simpa using hy))
      simpa [neg_sub] using (Submodule.span ℝ (C - ({x} : Set H))).neg_mem hm
    obtain ⟨c, hc', z, hz, hcz⟩ := (ConvexCone.mem_hull_of_convex hc).mp hneg
    change c • z = x - y at hcz
    refine ⟨1 + c⁻¹, by linarith [inv_pos.mpr hc'], ?_⟩
    have hs : c⁻¹ • (x - y) = z := by
      rw [← hcz, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
    have hl : AffineMap.lineMap y x (1 + c⁻¹) = z + x := by
      rw [AffineMap.lineMap_apply_module', add_smul, one_smul, hs]
      abel
    rw [hl]
    exact (htranslate z).mp hz
  · intro hx
    have hxC := intrinsicInterior_subset hx
    let K := ConvexCone.hull ℝ (C - ({x} : Set H))
    have hgen : ∀ z ∈ C - ({x} : Set H), -z ∈ K := by
      intro z hz
      obtain ⟨t, ht, hm⟩ := exists_lineMap_mem_of_mem_intrinsicInterior hx ((htranslate z).mp hz)
      have hl : AffineMap.lineMap (z + x) x t = (t - 1) • (-z) + x := by
        rw [AffineMap.lineMap_apply_module']
        have he : x - (z + x) = -z := by abel
        rw [he, sub_smul, one_smul]
        abel
      rw [hl] at hm
      exact (ConvexCone.mem_hull_of_convex hc).mpr
        ⟨(t - 1)⁻¹, by positivity, (t - 1) • (-z), (htranslate _).mpr hm,
          by
            change (t - 1)⁻¹ • ((t - 1) • (-z)) = -z
            rw [smul_smul, inv_mul_cancel₀ (sub_pos.mpr ht).ne', one_smul]⟩
    refine Set.mem_relativeInterior_iff.mpr ⟨hxC, Set.Subset.antisymm ?_ ?_⟩
    · exact ConvexCone.hull_min (C := (Submodule.span ℝ _).toConvexCone)
        fun _ hy ↦ Submodule.subset_span hy
    · intro y hy
      have hm : y ∈ Submodule.span ℝ (K : Set H) :=
        Submodule.span_mono ConvexCone.subset_hull hy
      rw [show (y ∈ Submodule.span ℝ (K : Set H)) ↔
          y ∈ (Submodule.span ℝ (K : Set H) : Set H) from Iff.rfl,
        K.coe_span_eq_sub_self ⟨0, ConvexCone.subset_hull ((htranslate 0).mpr (by simpa))⟩] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_sub.mp hm
      obtain ⟨r, hr, w, hw, hrv⟩ := (ConvexCone.mem_hull_of_convex hc).mp hv
      change r • w = v at hrv
      change u - v ∈ K
      rw [← hrv, sub_eq_add_neg u (r • w), ← smul_neg]
      exact K.add_mem hu (K.smul_mem hr (hgen w hw))

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}

/-- The cone hull of a translated convex set in its linear span agrees with the ambient
cone hull under the subtype inclusion. -/
private theorem mem_hull_span_preimage_iff {C : Set H}
    (hC_convex : Convex ℝ C) {x : H} :
    let V : Submodule ℝ H := Submodule.span ℝ (C - ({x} : Set H))
    let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
    ∀ {v : V}, v ∈ cone T ↔ ((v : H) ∈ cone (C - ({x} : Set H))) := by
  let V : Submodule ℝ H := Submodule.span ℝ (C - ({x} : Set H))
  let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
  have htranslate_convex : Convex ℝ (C - ({x} : Set H)) := by
    -- Translate the convex set by `-x` so the source-facing difference set stays convex.
    simpa [sub_eq_add_neg, add_comm] using hC_convex.translate (-x)
  have hT_convex : Convex ℝ T := by
    -- Pull convexity back along the subtype inclusion of the translated span.
    simpa [T] using htranslate_convex.affine_preimage V.subtype.toAffineMap
  change ∀ {v : V}, v ∈ ConvexCone.hull ℝ T ↔
    (v : H) ∈ ConvexCone.hull ℝ (C - ({x} : Set H))
  intro v
  rw [ConvexCone.mem_hull_of_convex hT_convex,
    ConvexCone.mem_hull_of_convex htranslate_convex]
  constructor
  · intro hv
    rcases hv with ⟨c, hc, y, hy, rfl⟩
    exact ⟨c, hc, (y : H), hy, rfl⟩
  · intro hv
    rcases hv with ⟨c, hc, y, hy, hyv⟩
    refine ⟨c, hc, ⟨y, Submodule.subset_span hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyv

/-- The origin belongs to the core of a translated convex set in its linear span
exactly when the ambient cone hull fills that span. -/
private theorem zero_mem_core_span_iff_hull_eq_span {C : Set H}
    (hC_convex : Convex ℝ C) {x : H} (hx : x ∈ C) :
    let V : Submodule ℝ H := Submodule.span ℝ (C - ({x} : Set H))
    let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
    (0 : V) ∈ Set.core T ↔ cone (C - ({x} : Set H)) = (V : Set H) := by
  let V : Submodule ℝ H := Submodule.span ℝ (C - ({x} : Set H))
  let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
  have h0T : (0 : V) ∈ T := by
    -- The translated set contains the origin because `x ∈ C`.
    change (0 : H) ∈ C - ({x} : Set H)
    exact Set.mem_sub.mpr ⟨x, hx, x, by simp, sub_self x⟩
  have hTsub : T - ({(0 : V)} : Set V) = T := by
    -- Subtracting the origin from a set does not change it.
    ext v
    constructor
    · rintro ⟨u, hu, w, hw, huw⟩
      rcases Set.mem_singleton_iff.mp hw with rfl
      have huv : u = v := by simpa using huw
      simpa [huv] using hu
    · intro hv
      exact Set.mem_sub.mpr ⟨v, hv, 0, by simp, by simp⟩
  have hsubset : cone (C - ({x} : Set H)) ⊆ (V : Set H) := by
    -- The ambient cone stays inside the span generated by the translated set.
    refine ConvexCone.hull_min (C := V.toConvexCone) ?_
    exact fun y hy ↦ Submodule.subset_span hy
  have hcone :
      cone T = (univ : Set V) ↔ cone (C - ({x} : Set H)) = (V : Set H) := by
    constructor
    · intro hconeT
      apply Set.Subset.antisymm hsubset
      intro y hyV
      let yV : V := ⟨y, hyV⟩
      have hyV_cone : yV ∈ cone T := by simpa [hconeT]
      exact (mem_hull_span_preimage_iff hC_convex (x := x)).1 hyV_cone
    · intro hconeV
      ext v
      constructor
      · intro _
        simp
      · intro _
        have hvCone : (v : H) ∈ cone (C - ({x} : Set H)) := by
          rw [hconeV]
          exact v.property
        exact (mem_hull_span_preimage_iff hC_convex (x := x)).2 hvCone
  have hcore : (0 : V) ∈ Set.core T ↔ cone (C - ({x} : Set H)) = (V : Set H) := by
    rw [Set.mem_core_iff]
    constructor
    · rintro ⟨_, hconeT⟩
      exact hcone.1 <| by simpa [hTsub] using hconeT
    · intro hconeV
      refine ⟨h0T, ?_⟩
      simpa [hTsub] using hcone.2 hconeV
  simpa [V, T] using hcore

/-- The direction of the affine span is spanned by the translate by any point of the set. -/
private theorem direction_affineSpan_eq_span_translate {C : Set H} {x : H} (hx : x ∈ C) :
    (affineSpan ℝ C).direction = Submodule.span ℝ (C - ({x} : Set H)) := by
  rw [direction_affineSpan]
  simpa [vsub_eq_sub] using (vectorSpan_eq_span_vsub_set_right (k := ℝ) hx)

/-- The origin belongs to the core of a translated convex set in the direction of its affine
span exactly when the ambient cone hull fills that direction. -/
private theorem zero_mem_core_direction_iff_hull_eq_direction {C : Set H}
    (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    let V := (affineSpan ℝ C).direction
    let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
    (0 : V) ∈ Set.core T ↔ cone (C - ({x} : Set H)) = (V : Set H) := by
  have hspan := direction_affineSpan_eq_span_translate hx
  dsimp only
  generalize (affineSpan ℝ C).direction = V at hspan ⊢
  subst V
  exact zero_mem_core_span_iff_hull_eq_span hC hx

/-- Intrinsic-interior membership at a point is equivalent to interior membership at the
origin after translation into the direction of the affine span. -/
private theorem mem_intrinsicInterior_iff_zero_mem_interior_direction {C : Set H}
    {x : H} (hx : x ∈ C) :
    let V : Submodule ℝ H := (_root_.affineSpan ℝ C).direction
    let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
    x ∈ intrinsicInterior ℝ C ↔ (0 : V) ∈ interior T := by
  let xA : _root_.affineSpan ℝ C := ⟨x, subset_affineSpan ℝ C hx⟩
  -- Local instance justification (proof-local temporary data): The translation base point xA supplies the nonemptiness required for the affine span's normed torsor.
  letI : Nonempty (_root_.affineSpan ℝ C) := ⟨xA⟩
  let S : Set (_root_.affineSpan ℝ C) := ((↑) ⁻¹' C)
  let T : Set ((_root_.affineSpan ℝ C).direction) := ((↑) ⁻¹' (C - ({x} : Set H)))
  let e : ((_root_.affineSpan ℝ C).direction) ≃ₜ (_root_.affineSpan ℝ C) :=
    (AffineIsometryEquiv.vaddConst ℝ xA).toHomeomorph
  have hzero : e (0 : (_root_.affineSpan ℝ C).direction) = xA := by
    -- The translated origin maps back to the chosen base point in the affine span.
    apply Subtype.ext
    change ↑((0 : (_root_.affineSpan ℝ C).direction) +ᵥ xA) = x
    simp [xA]
  have hmem : x ∈ intrinsicInterior ℝ C ↔ xA ∈ interior S := by
    constructor
    · intro hxInt
      -- Unfold the intrinsic-interior image and identify the unique affine-span point above `x`.
      rcases hxInt with ⟨y, hy, hyx⟩
      have hy_eq : y = xA := by
        apply Subtype.ext
        simpa [xA] using hyx
      simpa [S] using hy_eq ▸ hy
    · intro hxA
      -- The canonical affine-span representative of `x` witnesses intrinsic-interior membership.
      exact ⟨xA, by simpa [S] using hxA, by simp [xA]⟩
  have hcoee (v : (_root_.affineSpan ℝ C).direction) :
      (((e v) : _root_.affineSpan ℝ C) : H) =
        ((v : ((_root_.affineSpan ℝ C).direction)) : H) + x := by
    -- In ambient coordinates, `vaddConst` is just translation by `x`.
    change ↑(v +ᵥ xA) = ↑v + x
    simp [xA]
  have hpre : e ⁻¹' S = T := by
    -- Pulling `C` back along the translation homeomorphism gives the translate `C - {x}`.
    ext v
    change (e v : H) ∈ C ↔ (v : H) ∈ C - ({x} : Set H)
    rw [hcoee, ← preimage_addLeft_eq_sub_singleton]
    change (v : H) + x ∈ C ↔ x + (v : H) ∈ C
    rw [add_comm]
  have hhomeo : xA ∈ interior S ↔ (0 : (_root_.affineSpan ℝ C).direction) ∈ interior T := by
    constructor
    · intro hxA
      -- Transport interior membership from `xA` to the origin through the translation homeomorphism.
      have hpreimage : (0 : (_root_.affineSpan ℝ C).direction) ∈ e ⁻¹' interior S := by
        simpa [hzero] using hxA
      rw [e.preimage_interior, hpre] at hpreimage
      simpa using hpreimage
    · intro h0
      -- Transport the origin interior point back to `xA`.
      have hpreimage : (0 : (_root_.affineSpan ℝ C).direction) ∈ e ⁻¹' interior S := by
        rw [e.preimage_interior, hpre]
        simpa using h0
      simpa [hzero] using hpreimage
  exact hmem.trans hhomeo

/-- In finite dimension, the translated copy of a nonempty convex set has nonempty interior
inside the direction of its affine span. -/
private theorem interior_nonempty_translated_direction_preimage {C : Set H}
    [FiniteDimensional ℝ H] (hC_convex : Convex ℝ C) {x : H} (hx : x ∈ C) :
    let V : Submodule ℝ H := (_root_.affineSpan ℝ C).direction
    let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
    (interior T).Nonempty := by
  let V : Submodule ℝ H := (_root_.affineSpan ℝ C).direction
  let T : Set V := ((↑) ⁻¹' (C - ({x} : Set H)))
  have htranslate_convex : Convex ℝ (C - ({x} : Set H)) := by
    -- Translation preserves convexity of the source set.
    simpa [sub_eq_add_neg, add_comm] using hC_convex.translate (-x)
  have hT_convex : Convex ℝ T := by
    -- Pull the translated convex set back to the direction subtype.
    simpa [T] using htranslate_convex.affine_preimage V.subtype.toAffineMap
  have h0T : (0 : V) ∈ T := by
    -- The origin corresponds to the trivial translate of `x`.
    change (0 : H) ∈ C - ({x} : Set H)
    exact Set.mem_sub.mpr ⟨x, hx, x, by simp, sub_self x⟩
  have hVeq : V = Submodule.span ℝ (C - ({x} : Set H)) :=
    direction_affineSpan_eq_span_translate hx
  have himage : V.subtype '' T = C - ({x} : Set H) := by
    -- The subtype coercion identifies the translated direction copy with the ambient translate.
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      have hyV : y ∈ V := by
        simpa [hVeq] using
          (Submodule.subset_span hy : y ∈ Submodule.span ℝ (C - ({x} : Set H)))
      exact ⟨⟨y, hyV⟩, hy, rfl⟩
  have hVimage : V = Submodule.span ℝ (V.subtype '' T) := by
    -- The direction is spanned by the translated copy itself.
    rw [himage]
    exact hVeq
  have hspanTopLe : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ T := by
    intro v _
    have hvSpan : (v : H) ∈ Submodule.span ℝ (V.subtype '' T) := hVimage ▸ v.property
    have hvMap : (v : H) ∈ Submodule.map V.subtype (Submodule.span ℝ T) := by
      rw [← Submodule.span_image (f := V.subtype) (s := T)]
      exact hvSpan
    rcases Submodule.mem_map.1 hvMap with ⟨w, hw, hwv⟩
    have hw_eq : w = v := by
      apply Subtype.ext
      exact hwv
    simpa [hw_eq] using hw
  have hspanTop : Submodule.span ℝ T = ⊤ := top_le_iff.mp hspanTopLe
  have hvectorTop : vectorSpan ℝ T = ⊤ := by
    -- Because the translated set contains the origin, its affine span is controlled by its span.
    rw [vectorSpan_eq_span_vsub_set_right (k := ℝ) (s := T) (p := (0 : V)) h0T]
    simpa [vsub_eq_sub] using hspanTop
  have haffTop : affineSpan ℝ T = ⊤ := by
    exact
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, h0T⟩).2
        hvectorTop
  exact (Convex.interior_nonempty_iff_affineSpan_eq_top hT_convex).2 haffTop

variable [hComplete : CompleteSpace H]

include hComplete

/-- The interior and the cone-defined core of a convex set with nonempty interior coincide. -/
theorem Convex.interior_eq_core (hC : Convex ℝ C) (hne : (interior C).Nonempty) :
    interior C = Set.core C := by
  ext x
  rw [Set.mem_core_iff, ← mem_interior_iff_hull_translate_eq_univ hC hne x]
  exact ⟨fun hx ↦ ⟨interior_subset hx, hx⟩, And.right⟩

/-- A convex set with nonempty interior has strong relative interior equal to its interior. -/
theorem interior_eq_strongRelativeInterior_of_convex_nonempty_interior
    (hC : Convex ℝ C) (hne : (interior C).Nonempty) : interior C = sri C := by
  ext x
  rw [Set.mem_strongRelativeInterior_iff]
  constructor
  · intro hx
    refine ⟨interior_subset hx, ?_⟩
    rw [(mem_interior_iff_hull_translate_eq_univ hC hne x).mp hx,
      span_translate_eq_top_of_nonempty_interior hne (interior_subset hx)]
    simp
  · rintro ⟨hx, hc⟩
    apply (mem_interior_iff_hull_translate_eq_univ hC hne x).mpr
    rw [span_translate_eq_top_of_nonempty_interior hne hx] at hc
    simpa using hc

/-- A convex set with nonempty interior has relative interior equal to its interior. -/
theorem Convex.interior_eq_relativeInterior (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) : interior C = ri C := by
  ext x
  rw [Set.mem_relativeInterior_iff]
  constructor
  · intro hx
    exact ⟨interior_subset hx, by
      rw [span_translate_eq_top_of_nonempty_interior hne (interior_subset hx)]
      simpa using (mem_interior_iff_hull_translate_eq_univ hC hne x).mp hx⟩
  · rintro ⟨hx, hc⟩
    apply (mem_interior_iff_hull_translate_eq_univ hC hne x).mpr
    rw [span_translate_eq_top_of_nonempty_interior hne hx] at hc
    simpa using hc

/-- A convex set with nonempty interior has quasirelative interior equal to its interior. -/
theorem Convex.interior_eq_quasiRelativeInterior {C : Set H}
    (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty) :
    interior C = qri C := by
  ext x
  constructor
  · intro hx
    have hxC : x ∈ C := interior_subset hx
    have hcone :
        cone (C - ({x} : Set H)) = (univ : Set H) :=
      (mem_interior_iff_hull_translate_eq_univ
        hC_convex hC_int_nonempty x).mp hx
    have hspan_top :
        Submodule.span ℝ (C - ({x} : Set H)) = ⊤ :=
      span_translate_eq_top_of_nonempty_interior hC_int_nonempty hxC
    -- The cone and its closed span are both the whole space once the translated span is `⊤`.
    refine Set.mem_quasiRelativeInterior_iff.mpr ⟨hxC, ?_⟩
    rw [hcone, hspan_top]
    simp
  · intro hx
    rcases Set.mem_quasiRelativeInterior_iff.mp hx with ⟨hxC, hclosureCone⟩
    let D : Set H := cone (C - ({x} : Set H))
    have hspan_top :
        Submodule.span ℝ (C - ({x} : Set H)) = ⊤ :=
      span_translate_eq_top_of_nonempty_interior hC_int_nonempty hxC
    have hD_closure : closure D = (univ : Set H) := by
      rw [hspan_top] at hclosureCone
      simpa [D] using hclosureCone
    have htranslate_int_nonempty : (interior (C - ({x} : Set H))).Nonempty := by
      rcases hC_int_nonempty with ⟨z, hz⟩
      refine ⟨z - x, ?_⟩
      have hz_pre : z - x ∈ (Homeomorph.addLeft x) ⁻¹' interior C := by
        simpa [sub_eq_add_neg, add_assoc] using hz
      have hz_int : z - x ∈ interior ((Homeomorph.addLeft x) ⁻¹' C) := by
        rwa [(Homeomorph.addLeft x).preimage_interior C] at hz_pre
      rw [preimage_addLeft_eq_sub_singleton C x] at hz_int
      exact hz_int
    have hD_convex : Convex ℝ D := by
      simpa [D, Set.cone_def] using (ConvexCone.hull ℝ (C - ({x} : Set H))).convex
    have hD_int_nonempty : (interior D).Nonempty := by
      rcases htranslate_int_nonempty with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      -- The translated set sits inside its cone hull, so an open neighborhood in the translate
      -- is also an open neighborhood inside the cone.
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hy) <| by
        intro z hz
        exact ConvexCone.subset_hull hz
    have hD_int_eq :
        interior (closure D) = interior D :=
      hD_convex.interior_closure_eq_interior_of_nonempty_interior hD_int_nonempty
    have hD_int_univ : interior D = (univ : Set H) := by
      calc
        interior D = interior (closure D) := hD_int_eq.symm
        _ = (univ : Set H) := by rw [hD_closure]; simp
    have hcone : D = (univ : Set H) := by
      ext y
      constructor
      · intro _
        simp
      · intro _
        have hy_int : y ∈ interior D := by simpa [hD_int_univ]
        exact interior_subset hy_int
    -- A dense cone that already contains an open subset must be all of `H`.
    exact (mem_interior_iff_hull_translate_eq_univ
      hC_convex hC_int_nonempty x).mpr <| by simpa [D] using hcone



/-- A nonempty convex set in a finite-dimensional real Hilbert space has nonempty relative
interior. -/
theorem Convex.relativeInterior_nonempty {C : Set H} [FiniteDimensional ℝ H]
    (hne : C.Nonempty) (hC : Convex ℝ C) :
    (ri C).Nonempty := by
  rw [hC.relativeInterior_eq_intrinsicInterior]
  exact hne.intrinsicInterior hC

/-- The relative interior of a convex set in a finite-dimensional real Hilbert space has the
same closure as the set. -/
theorem Convex.closure_relativeInterior {C : Set H} [FiniteDimensional ℝ H]
    (hC : Convex ℝ C) : closure (ri C) = closure C := by
  rw [hC.relativeInterior_eq_intrinsicInterior, hC.closure_intrinsicInterior]

/-- Taking the closure of a convex set in a finite-dimensional real Hilbert space preserves
its relative interior. -/
theorem Convex.relativeInterior_closure {C : Set H} [FiniteDimensional ℝ H]
    (hC : Convex ℝ C) : ri (closure C) = ri C := by
  rw [hC.closure.relativeInterior_eq_intrinsicInterior, hC.relativeInterior_eq_intrinsicInterior,
    hC.intrinsicInterior_closure]

/-- For a convex set in a finite-dimensional real Hilbert space, strong relative interior
and relative interior coincide. -/
theorem Convex.strongRelativeInterior_eq_relativeInterior {C : Set H} [FiniteDimensional ℝ H]
    (_hC : Convex ℝ C) :
    sri C = ri C := by
  ext x
  rw [Set.mem_strongRelativeInterior_iff, Set.mem_relativeInterior_iff,
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- For a convex set in a finite-dimensional real Hilbert space, relative interior and
quasirelative interior coincide. -/
theorem Convex.relativeInterior_eq_quasiRelativeInterior {C : Set H} [FiniteDimensional ℝ H]
    (_hC_convex : Convex ℝ C) :
    ri C = qri C := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_relativeInterior_iff.mp hx with ⟨hxC, hcone⟩
    refine Set.mem_quasiRelativeInterior_iff.mpr ⟨hxC, ?_⟩
    -- In finite dimension, the span of the translate is already closed.
    rw [hcone, (Submodule.closed_of_finiteDimensional (Submodule.span ℝ (C - ({x} : Set H)))).submodule_topologicalClosure_eq]
    simpa using
      (Submodule.closed_of_finiteDimensional
        (Submodule.span ℝ (C - ({x} : Set H)))).closure_eq
  · intro hx
    rcases Set.mem_quasiRelativeInterior_iff.mp hx with ⟨hxC, hclosureCone⟩
    let D : Set H := cone (C - ({x} : Set H))
    let V : Submodule ℝ H := Submodule.span ℝ (C - ({x} : Set H))
    have hD_convex : Convex ℝ D := by
      -- The convex-cone hull is convex as a set.
      simpa [D, Set.cone_def] using (ConvexCone.hull ℝ (C - ({x} : Set H))).convex
    have hDclosure : closure D = (V : Set H) := by
      -- The `qri` hypothesis identifies the closed cone with the translated span.
      calc
        closure D = ((V.topologicalClosure : Submodule ℝ H) : Set H) := by
          simpa [D, V] using hclosureCone
        _ = (V : Set H) := by
          exact congrArg (fun W : Submodule ℝ H ↦ (W : Set H))
            (Submodule.closed_of_finiteDimensional V).submodule_topologicalClosure_eq
    have hriD : ri D = (V : Set H) := by
      -- Closure preserves relative interior, and the closed cone is the translated span.
      calc
        ri D = ri (closure D) := by
          symm
          exact Convex.relativeInterior_closure hD_convex
        _ = ri (V : Set H) := by rw [hDclosure]
        _ = (V : Set H) := Submodule.relativeInterior_eq_self V
    have h0riD : (0 : H) ∈ ri D := by
      simpa [hriD] using (show (0 : H) ∈ (V : Set H) from Submodule.zero_mem V)
    rcases Set.mem_relativeInterior_iff.mp h0riD with ⟨h0D, hconeD⟩
    have hDsub : D - ({(0 : H)} : Set H) = D := by
      -- Subtracting the origin does not change the cone.
      ext y
      constructor
      · rintro ⟨z, hz, w, hw, hzw⟩
        rcases Set.mem_singleton_iff.mp hw with rfl
        have hzy : z = y := by simpa using hzw
        simpa [hzy] using hz
      · intro hy
        exact Set.mem_sub.mpr ⟨y, hy, 0, by simp, by simp⟩
    have hconeD' : cone D = (Submodule.span ℝ D : Set H) := by
      -- Evaluate the relative-interior criterion at the origin.
      simpa [hDsub] using hconeD
    have hspanD_eq : Submodule.span ℝ D = V := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        intro y hy
        change y ∈ V
        exact ConvexCone.hull_min (C := V.toConvexCone) (fun z hz ↦ Submodule.subset_span hz) hy
      · refine Submodule.span_le.2 ?_
        intro y hy
        exact Submodule.subset_span (ConvexCone.subset_hull hy)
    have hD_eq : D = (V : Set H) := by
      calc
        D = cone D := by
          symm
          exact (ConvexCone.gc_hull_coe (R := ℝ) (M := H)).u_l_u_eq_u _
        _ = (Submodule.span ℝ D : Set H) := hconeD'
        _ = (V : Set H) := by rw [hspanD_eq]
    -- The cone criterion has upgraded from closed span to ordinary span.
    refine Set.mem_relativeInterior_iff.mpr ⟨hxC, ?_⟩
    simpa [D, V] using hD_eq


/-- When two convex sets in a finite-dimensional real Hilbert space have a common relative
interior point, the relative interior of their intersection is the intersection of their
relative interiors. -/
theorem Convex.relativeInterior_inter [FiniteDimensional ℝ H] {C D : Set H}
    (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hne : (ri C ∩ ri D).Nonempty) : ri (C ∩ D) = ri C ∩ ri D := by
  rw [(hC.inter hD).relativeInterior_eq_intrinsicInterior, hC.relativeInterior_eq_intrinsicInterior,
    hD.relativeInterior_eq_intrinsicInterior] at ⊢
  rw [hC.relativeInterior_eq_intrinsicInterior, hD.relativeInterior_eq_intrinsicInterior] at hne
  let S : Bool → Set H := fun b ↦ if b then C else D
  have hs : ∀ b, Convex ℝ (S b) := by
    intro b
    cases b <;> simpa [S]
  have hpair {T : Bool → Set H} : (⋂ b, T b) = T true ∩ T false := by
    ext x
    simp [Bool.forall_bool, and_comm]
  have he := intrinsicInterior_iInter_eq_iInter_intrinsicInterior_of_finite S hs
    (by simpa [hpair, S] using hne)
  simpa [hpair, S] using he

end
