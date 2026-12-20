/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.InfimalConvolution
import ReasLib.Analysis.Convex.Polyhedral.LinearMap
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Analysis.Convex.BlockSum
import ReasLib.Analysis.Convex.Polyhedral.Function.LinearMap
import ReasLib.Analysis.Convex.Polyhedral.Function.Sum
import ReasLib.Data.EReal.RealBounds

/-!
# Infimal convolution of polyhedral convex functions

For two proper polyhedral convex functions, the real-height epigraph of the
infimal convolution is the Minkowski sum of their epigraphs. The convolution
is polyhedral, and every finite value is attained by a decomposition of the
argument. If the convolution is proper, attainment holds at every argument.

Polyhedrality and attainment at finite values also hold for nonempty finite
families. The empty-family convolution is the indicator of the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

public section

open scoped BigOperators Pointwise

/-- The fiber infimum of a sum of functions on the two coordinate blocks along
block addition is their infimal convolution. -/
private theorem imageUnderLinearMap_blockSum_eq_infimal_convolution
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) :
    let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projXLinearMap
    let B : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projLamLinearMap
    imageUnderLinearMap (A + B) (fun z => f (A z) + g (B z)) = infimal_convolution f g := by
  dsimp only
  funext x
  rw [show infimal_convolution f g x = _ from infimal_convolution_eq_sInf_add f g x,
    imageUnderLinearMap]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨projXLinearMap z, projLamLinearMap z, hz, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨Fin.append u v, ?_, ?_⟩
    · rwa [LinearMap.add_apply, projXLinearMap_append, projLamLinearMap_append]
    · rw [projXLinearMap_append, projLamLinearMap_append]

/-- If neither function takes the value `⊥`, projecting the real-height epigraph
of their blockwise sum along block addition gives the Minkowski sum of their epigraphs. -/
private theorem image_epigraph_blockSum_eq_add
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projXLinearMap
    let B : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projLamLinearMap
    (linearMap_prod (A + B)) '' epigraph Set.univ (fun z => f (A z) + g (B z)) =
      epigraph Set.univ f + epigraph Set.univ g := by
  dsimp only
  ext p
  constructor
  · rintro ⟨⟨z, μ⟩, hz, rfl⟩
    obtain ⟨r, s, hr, hs, hrs⟩ := EReal.exists_real_split_of_add_le_coe
      (hf (projXLinearMap z)) (hg (projLamLinearMap z)) (mem_epigraph_univ_iff.mp hz)
    exact ⟨(projXLinearMap z, r), mem_epigraph_univ_iff.mpr hr,
      (projLamLinearMap z, s), mem_epigraph_univ_iff.mpr hs, Prod.ext rfl hrs⟩
  · rintro ⟨⟨u, r⟩, hu, ⟨v, s⟩, hv, rfl⟩
    refine ⟨(Fin.append u v, r + s), mem_epigraph_univ_iff.mpr ?_, ?_⟩
    · change f (projXLinearMap (Fin.append u v)) + g (projLamLinearMap (Fin.append u v)) ≤
        ((r + s : ℝ) : EReal)
      rw [projXLinearMap_append, projLamLinearMap_append, EReal.coe_add]
      exact add_le_add (mem_epigraph_univ_iff.mp hu) (mem_epigraph_univ_iff.mp hv)
    · rw [linearMap_prod_apply]
      rw [LinearMap.add_apply, projXLinearMap_append, projLamLinearMap_append]
      rfl

/-- For polyhedral convex functions that never take the value `⊥`, the real-height
epigraph of their blockwise sum has closed image under block addition. -/
private theorem isClosed_image_epigraph_blockSum
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) (hg : IsPolyhedralConvexFunction n g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projXLinearMap
    let B : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projLamLinearMap
    IsClosed ((linearMap_prod (A + B)) '' epigraph Set.univ (fun z => f (A z) + g (B z))) := by
  dsimp only
  let e := prodLinearEquiv_append_coord n
  let home := e.toAffineEquiv.toContinuousAffineEquiv.toHomeomorph
  have hf' : IsPolyhedralConvexSet (n + 1) (e '' epigraph Set.univ f) := hf.2
  have hg' : IsPolyhedralConvexSet (n + 1) (e '' epigraph Set.univ g) := hg.2
  have hclosed : IsClosed (e '' (epigraph Set.univ f + epigraph Set.univ g)) := by
    rw [show e '' (epigraph Set.univ f + epigraph Set.univ g) =
      e '' epigraph Set.univ f + e '' epigraph Set.univ g from
        Set.image_image2_distrib (map_add e)]
    exact (hf'.add hg').closed_finite_faces.1
  refine (home.isClosed_image (s := _)).1 ?_
  change IsClosed (e '' _)
  rw [image_epigraph_blockSum_eq_add hf_bot hg_bot]
  exact hclosed

/-- For two proper polyhedral convex functions, the real-height epigraph of their
infimal convolution is the Minkowski sum of their real-height epigraphs. -/
theorem IsPolyhedralConvexFunction.epigraph_infimalConvolution
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) (hg : IsPolyhedralConvexFunction n g)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (hg_proper : ProperConvexFunctionOn Set.univ g) :
    epigraph Set.univ (infimal_convolution f g) = epigraph Set.univ f + epigraph Set.univ g := by
  have hf_bot (x : Fin n → ℝ) := hf_proper.2.2 x (Set.mem_univ x)
  have hg_bot (x : Fin n → ℝ) := hg_proper.2.2 x (Set.mem_univ x)
  let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projXLinearMap
  let B : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projLamLinearMap
  let h := fun z => f (A z) + g (B z)
  have hclosed : IsClosed (linearMap_prod (A + B) '' epigraph Set.univ h) :=
    isClosed_image_epigraph_blockSum hf hg hf_bot hg_bot
  have hepi : epigraph Set.univ (imageUnderLinearMap (A + B) h) =
      linearMap_prod (A + B) '' epigraph Set.univ h :=
    epigraph_infimum_eq_image_of_closed_image (A + B) hclosed
  rw [← imageUnderLinearMap_blockSum_eq_infimal_convolution f g]
  exact hepi.trans (image_epigraph_blockSum_eq_add hf_bot hg_bot)

/-- Appending the real epigraph height as a coordinate gives a polyhedral set
for the infimal convolution of two proper polyhedral convex functions. -/
private theorem isPolyhedral_appended_epigraph_infimal_convolution
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) (hg : IsPolyhedralConvexFunction n g)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (hg_proper : ProperConvexFunctionOn Set.univ g) :
    IsPolyhedralConvexSet (n + 1)
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph Set.univ (infimal_convolution f g)) := by
  rw [hf.epigraph_infimalConvolution hg hf_proper hg_proper]
  let e := prodLinearEquiv_append_coord n
  change IsPolyhedralConvexSet (n + 1) (e '' (epigraph Set.univ f + epigraph Set.univ g))
  rw [show e '' (epigraph Set.univ f + epigraph Set.univ g) =
    e '' epigraph Set.univ f + e '' epigraph Set.univ g from
      Set.image_image2_distrib (map_add e)]
  exact hf.2.add hg.2

/-- A finite value of the infimal convolution of two proper polyhedral convex
functions is attained by a decomposition of the argument. -/
theorem IsPolyhedralConvexFunction.exists_infimalConvolution_minimizer_of_finite
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) (hg : IsPolyhedralConvexFunction n g)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (hg_proper : ProperConvexFunctionOn Set.univ g)
    (x : Fin n → ℝ) {r : ℝ} (hr : infimal_convolution f g x = (r : EReal)) :
    ∃ y : Fin n → ℝ, infimal_convolution f g x = f (x - y) + g y := by
  have hx : (x, r) ∈ epigraph Set.univ (infimal_convolution f g) :=
    mem_epigraph_univ_iff.mpr hr.le
  rw [hf.epigraph_infimalConvolution hg hf_proper hg_proper] at hx
  obtain ⟨⟨u, a⟩, hu, ⟨v, b⟩, hv, huv⟩ := hx
  have huv_x : u + v = x := congrArg Prod.fst huv
  have hab : a + b = r := congrArg Prod.snd huv
  have hlower : infimal_convolution f g x ≤ f u + g v := by
    rw [show infimal_convolution f g x = _ from infimal_convolution_eq_sInf_add f g x]
    exact sInf_le ⟨u, v, huv_x, rfl⟩
  have hupper : f u + g v ≤ infimal_convolution f g x := by
    rw [hr, ← hab, EReal.coe_add]
    exact add_le_add (mem_epigraph_univ_iff.mp hu) (mem_epigraph_univ_iff.mp hv)
  exact ⟨v, (le_antisymm hlower hupper).trans
    (congrArg (fun z => f z + g v) (eq_sub_iff_add_eq.mpr huv_x))⟩

/-- The infimal convolution of two proper polyhedral convex functions is
polyhedral convex. If the convolution is proper, every argument admits a
decomposition attaining the infimum. -/
theorem IsPolyhedralConvexFunction.infimalConvolution
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) (hg : IsPolyhedralConvexFunction n g)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (hg_proper : ProperConvexFunctionOn Set.univ g) :
    IsPolyhedralConvexFunction n (infimal_convolution f g) ∧
      (ProperConvexFunctionOn Set.univ (infimal_convolution f g) →
        ∀ x : Fin n → ℝ, ∃ y : Fin n → ℝ,
          infimal_convolution f g x = f (x - y) + g y) := by
  have hconv := infimal_convolution.isConvex_of_ne_bot f g
    ((convexFunctionOn_univ_iff_is_convex_function f).1 hf.1)
    ((convexFunctionOn_univ_iff_is_convex_function g).1 hg.1)
    (fun x => hf_proper.2.2 x (Set.mem_univ x))
    (fun x => hg_proper.2.2 x (Set.mem_univ x))
  refine ⟨⟨(convexFunctionOn_univ_iff_is_convex_function _).2 hconv,
    isPolyhedral_appended_epigraph_infimal_convolution hf hg hf_proper hg_proper⟩, ?_⟩
  intro hproper x
  by_cases htop : infimal_convolution f g x = ⊤
  · exact infimal_convolution.exists_minimizer_of_eq_top htop
  · have hbot := hproper.2.2 x (Set.mem_univ x)
    exact hf.exists_infimalConvolution_minimizer_of_finite hg hf_proper hg_proper x
      (EReal.coe_toReal htop hbot).symm

/-- The infimal convolution of a positive finite family of proper polyhedral convex
functions is polyhedral convex. At every real-valued point there is a decomposition
attaining the infimum. -/
theorem IsPolyhedralConvexFunction.infimalConvolutionFamily
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal) (hmPos : 0 < m)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    IsPolyhedralConvexFunction n (_root_.infimalConvolutionFamily f) ∧
      ∀ (x : Fin n → ℝ) {r : ℝ}, _root_.infimalConvolutionFamily f x = (r : EReal) →
        ∃ u : Fin m → Fin n → ℝ, (∑ i, u i) = x ∧
          _root_.infimalConvolutionFamily f x = ∑ i, f i (u i) := by
  classical
  let P (i : Fin m) := EuclideanSpace.blockProjCoord (n := n) i
  let A : (Fin (m * n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := ∑ i, P i
  let g (i : Fin m) (z : Fin (m * n) → ℝ) := f i (P i z)
  have hproperBlocks (i : Fin m) : ProperConvexFunctionOn Set.univ (g i) :=
    properConvexFunctionOn_precomp_linearMap_surjective
      (P i) (EuclideanSpace.blockProjCoord_surjective i) (hproper i)
  have hdom :
      (⋂ i : {i : Fin m // i ∈ (Set.univ : Set (Fin m))},
        effectiveDomain Set.univ (g i)).Nonempty := by
    obtain ⟨z, hz⟩ := properConvexFunctionOn_effectiveDomain_nonempty
      (ERealConvex.properConvexFunctionOn_blockSum f hproper)
    rw [ERealConvex.effectiveDomain_blockSum f
      (fun i x => (hproper i).2.2 x (Set.mem_univ x))] at hz
    exact ⟨z, Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hz i.1⟩
  have hpolySum : IsPolyhedralConvexFunction (m * n) (fun z => ∑ i, g i z) := by
    simpa using IsPolyhedralConvexFunction.sum_filter_of_common_domain g Set.univ
      (fun i _ => IsPolyhedralConvexFunction.linear_preimage (P i) (hpoly i))
      hproperBlocks hdom
      (Set.nonempty_iff_ne_empty.mp ⟨⟨0, hmPos⟩, Set.mem_univ _⟩)
  have hA (z : Fin (m * n) → ℝ) : A z = ∑ i, P i z :=
    LinearMap.sum_apply _ _ _
  have hImage :
      imageUnderLinearMap A (fun z => ∑ i, g i z) = _root_.infimalConvolutionFamily f := by
    funext x
    rw [imageUnderLinearMap, infimalConvolutionFamily_apply]
    congr 1
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun i => P i z, (hA z).symm.trans hz, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨EuclideanSpace.unblock u, ?_, ?_⟩
      · simpa only [hA, P, EuclideanSpace.blockProjCoord_unblock] using hu
      · simp only [g, P, EuclideanSpace.blockProjCoord_unblock]
  refine ⟨hImage ▸ IsPolyhedralConvexFunction.linear_image A hpolySum, ?_⟩
  intro x r hr
  obtain ⟨z, hz, hval⟩ := IsPolyhedralConvexFunction.exists_fiber_minimizer A hpolySum x
    ⟨r, by rwa [hImage]⟩
  exact ⟨fun i => P i z, (hA z).symm.trans hz, by simpa only [hImage] using hval⟩

/-- The infimal convolution of finitely many proper polyhedral convex functions
is polyhedral, including the empty family whose convolution is the indicator of zero. -/
theorem IsPolyhedralConvexFunction.infimalConvolutionFamily_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    IsPolyhedralConvexFunction n (_root_.infimalConvolutionFamily f) := by
  cases m with
  | zero =>
    rw [infimalConvolutionFamily_eq_indicator_of_isEmpty f]
    exact (isPolyhedralConvexSet_singleton_zero (m := n)).extendedIndicator
  | succ m =>
    exact (IsPolyhedralConvexFunction.infimalConvolutionFamily f (Nat.succ_pos m)
      hpoly hproper).1
