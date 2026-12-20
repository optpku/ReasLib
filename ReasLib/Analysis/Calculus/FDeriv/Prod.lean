/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Derivatives on products

Assemble a joint derivative from a derivative on one slice and a continuous
partial. Conversely, take spatial derivatives of jointly smooth functions.
Only the spatial factor has to be open, which allows arbitrary parameter sets.
-/

public section

open Set Filter Metric Asymptotics
open scoped Topology ContDiff

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- To differentiate on a product it suffices to know the first derivative
on the fixed slice and continuity of the other partial at the base point. -/
theorem HasFDerivAt.coprod_of_continuousAt_snd
    {f : E × F → G} {x : E} {y : F} {A : E →L[ℝ] G} {B : E × F → F →L[ℝ] G}
    (hx : HasFDerivAt (fun z => f (z, y)) A x)
    (hy : ∀ᶠ p in 𝓝 (x, y), HasFDerivAt (fun w => f (p.1, w)) (B p) p.2)
    (hc : ContinuousAt B (x, y)) :
    HasFDerivAt f (A.coprod (B (x, y))) (x, y) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  have h₁ := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hx).bound he
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.mp
    (hy.and (hc.eventually (eventually_mem_set.mpr (ball_mem_nhds _ he))))
  have hfst : Tendsto (Prod.fst : E × F → E) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [hfst.eventually h₁, ball_mem_nhds (0 : E × F) hd] with p hp hpd
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hpd
  have hloc (w : F) (hw : w ∈ ball y d) := hb (y := (x + p.1, w)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hpd.1, hw⟩)
  have h₂ := (convex_ball y d).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun w => f (x + p.1, w)) (f' := fun w => B (x + p.1, w))
    (fun w hw => (hloc w hw).1.hasFDerivWithinAt)
    (φ := B (x, y)) (C := ε / 2)
    (fun w hw => by simpa only [mem_ball, dist_eq_norm] using
      (show dist (B (x + p.1, w)) (B (x, y)) ≤ ε / 2 from (mem_ball.mp (hloc w hw).2).le))
    (mem_ball_self hd) (show y + p.2 ∈ ball y d by simpa using hpd.2)
  rw [add_sub_cancel_left] at h₂
  have heq : f ((x, y) + p) - f (x, y) - A.coprod (B (x, y)) p =
      (f (x + p.1, y) - f (x, y) - A p.1) +
        (f (x + p.1, y + p.2) - f (x + p.1, y) - B (x, y) p.2) := by
    change f (x + p.1, y + p.2) - f (x, y) - (A p.1 + B (x, y) p.2) = _
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add hp h₂).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) he.le)
    (mul_le_mul_of_nonneg_left (norm_snd_le p) he.le)).trans_eq
      (by rw [← add_mul, add_halves])

/-- The second partial in the time variable can be specified as a velocity. -/
theorem HasFDerivAt.coprod_of_hasDerivAt_snd
    {f : E × ℝ → G} {x : E} {t : ℝ} {A : E →L[ℝ] G} {v : E × ℝ → G}
    (hx : HasFDerivAt (fun z => f (z, t)) A x)
    (ht : ∀ᶠ p in 𝓝 (x, t), HasDerivAt (fun w => f (p.1, w)) (v p) p.2)
    (hc : ContinuousAt v (x, t)) :
    HasFDerivAt f (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ (v (x, t)))) (x, t) :=
  HasFDerivAt.coprod_of_continuousAt_snd (B := fun p => ContinuousLinearMap.toSpanSingleton ℝ (v p))
    hx ht ((ContinuousLinearMap.toSpanSingletonLIE ℝ G).continuous.continuousAt.comp hc)

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Assemble two continuously varying operators on the summands. -/
theorem ContDiffOn.clm_coprod {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {L : X → E →L[𝕜] G} {R : X → F →L[𝕜] G} {U : Set X} {n : ℕ∞ω}
    (hL : ContDiffOn 𝕜 n L U) (hR : ContDiffOn 𝕜 n R U) :
    ContDiffOn 𝕜 n (fun p => (L p).coprod (R p)) U :=
  (ContinuousLinearMap.coprodEquivL (𝕜 := 𝕜) (E := E) (F := F) (G := G) 𝕜).contDiff.comp_contDiffOn
    (hL.prodMk hR)

/-- A joint derivative given as the sum of two smooth partial derivatives
raises regularity by one order. -/
theorem contDiffOn_succ_of_hasFDerivAt_coprod
    {U : Set (E × F)} {f : E × F → G} {n : ℕ∞}
    {L : E × F → E →L[𝕜] G} {R : E × F → F →L[𝕜] G}
    (hU : IsOpen U) (hL : ContDiffOn 𝕜 n L U) (hR : ContDiffOn 𝕜 n R U)
    (hd : ∀ p ∈ U, HasFDerivAt f ((L p).coprod (R p)) p) :
    ContDiffOn 𝕜 (n + 1) f U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,
    fun h => (WithTop.coe_ne_top h).elim,
    (hL.clm_coprod hR).congr fun p hp => (hd p hp).fderiv⟩

/-- The spatial partial derivative is the full derivative restricted to the
second summand. -/
theorem DifferentiableAt.fderiv_prodMk_right {f : E × F → G} {p : E × F}
    (h : DifferentiableAt 𝕜 f p) :
    fderiv 𝕜 (fun w => f (p.1, w)) p.2 =
      (fderiv 𝕜 f p).comp (ContinuousLinearMap.inr 𝕜 E F) :=
  (h.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- Differentiate an open spatial slice without any regularity condition on the
parameter set. In particular, the time interval may be closed or a singleton. -/
theorem ContDiffWithinAt.fderiv_prodMk_right {f : E × F → G} {S : Set E} {U : Set F}
    {p : E × F} {k n : ℕ∞ω} (hf : ContDiffWithinAt 𝕜 n f (S ×ˢ U) p)
    (hp : p ∈ S ×ˢ U) (hU : IsOpen U) (hk : k + 1 ≤ n) :
    ContDiffWithinAt 𝕜 k (fun q => fderiv 𝕜 (fun w => f (q.1, w)) q.2) (S ×ˢ U) p := by
  let H (q : E × F) (w : F) := f (q.1, w)
  have hm : MapsTo (fun z : (E × F) × F => (z.1.1, z.2)) ((S ×ˢ U) ×ˢ U) (S ×ˢ U) :=
    fun _ h => ⟨h.1.1, h.2⟩
  have hH : ContDiffWithinAt 𝕜 n (Function.uncurry H) ((S ×ˢ U) ×ˢ U) (p, p.2) :=
    hf.comp (p, p.2) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffWithinAt hm
  have hd := hH.fderivWithin (g := Prod.snd) contDiffWithinAt_snd hU.uniqueDiffOn hk hp
    (fun _ h => h.2)
  exact hd.congr (fun q hq => (fderivWithin_of_isOpen hU hq.2).symm)
    (fderivWithin_of_isOpen hU hp.2).symm

/-- A local spatial derivative costs one joint derivative. -/
theorem ContDiffAt.fderiv_prodMk_right {f : E × F → G} {p : E × F}
    {k n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f p) (hk : k + 1 ≤ n) :
    ContDiffAt 𝕜 k (fun q => fderiv 𝕜 (fun w => f (q.1, w)) q.2) p := by
  have h := hf.contDiffWithinAt (s := (univ : Set E) ×ˢ (univ : Set F))
  simpa only [univ_prod_univ, contDiffWithinAt_univ] using
    h.fderiv_prodMk_right (by simp) isOpen_univ hk

/-- Taking the derivative in the second variable of a jointly smooth map
on an open set costs one order of regularity. -/
theorem ContDiffOn.fderiv_prodMk_right {f : E × F → G} {U : Set (E × F)}
    {k n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f U) (ho : IsOpen U) (hk : k + 1 ≤ n) :
    ContDiffOn 𝕜 k (fun p => fderiv 𝕜 (fun w => f (p.1, w)) p.2) U := by
  exact fun p hp => ((hf.contDiffAt (ho.mem_nhds hp)).fderiv_prodMk_right hk).contDiffWithinAt

/-- The corresponding statement on the first factor, via the swap isometry. -/
theorem ContDiffOn.fderiv_prodMk_left {f : E × F → G} {U : Set (E × F)}
    {k n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f U) (ho : IsOpen U) (hk : k + 1 ≤ n) :
    ContDiffOn 𝕜 k (fun p => fderiv 𝕜 (fun w => f (w, p.2)) p.1) U := by
  have h : ContDiffOn 𝕜 n (f ∘ Prod.swap) (Prod.swap ⁻¹' U) :=
    hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hx => hx)
  exact (h.fderiv_prodMk_right (ho.preimage continuous_swap) hk).comp
    (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hx => hx)

/-- Joint regularity of the spatial derivatives of every order on a product.
A spatial derivative of order `r` leaves `k` joint derivatives when `k + r ≤ n`. -/
theorem ContDiffWithinAt.iteratedFDeriv_prodMk_right {f : E × F → G} {S : Set E} {U : Set F}
    {p : E × F} {k n : ℕ∞ω} (hf : ContDiffWithinAt 𝕜 n f (S ×ˢ U) p)
    (hp : p ∈ S ×ˢ U) (hU : IsOpen U)
    (r : ℕ) (hr : k + r ≤ n) :
    ContDiffWithinAt 𝕜 k (fun q => iteratedFDeriv 𝕜 r (fun w => f (q.1, w)) q.2) (S ×ˢ U) p := by
  induction r generalizing k with
  | zero =>
    exact (continuousMultilinearCurryFin0 𝕜 F G).symm.contDiff.contDiffAt.comp_contDiffWithinAt p
      (hf.of_le (by simpa using hr))
  | succ r ih =>
    have ht := ih (k := k + 1) (by
      rw [add_assoc, add_comm 1]
      simpa only [Nat.cast_succ] using hr)
    let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (r + 1) => F) G
    exact e.symm.contDiff.contDiffAt.comp_contDiffWithinAt p
      (ht.fderiv_prodMk_right hp hU le_rfl)

/-- Spatial derivatives of a jointly differentiable family at a point. -/
theorem ContDiffAt.iteratedFDeriv_prodMk_right {f : E × F → G} {p : E × F}
    {k n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f p) (r : ℕ) (hr : k + r ≤ n) :
    ContDiffAt 𝕜 k (fun q => iteratedFDeriv 𝕜 r (fun w => f (q.1, w)) q.2) p := by
  have h := hf.contDiffWithinAt (s := (univ : Set E) ×ˢ (univ : Set F))
  simpa only [univ_prod_univ, contDiffWithinAt_univ] using
    h.iteratedFDeriv_prodMk_right (by simp) isOpen_univ r hr

/-- Spatial derivatives of a jointly differentiable family on a product. -/
theorem ContDiffOn.iteratedFDeriv_prodMk_right {f : E × F → G} {S : Set E} {U : Set F}
    {k n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f (S ×ˢ U)) (hU : IsOpen U)
    (r : ℕ) (hr : k + r ≤ n) :
    ContDiffOn 𝕜 k (fun p => iteratedFDeriv 𝕜 r (fun w => f (p.1, w)) p.2) (S ×ˢ U) :=
  fun p hp => (hf p hp).iteratedFDeriv_prodMk_right hp hU r hr

/-- Smooth spatial derivatives on any product with an open spatial factor. -/
theorem ContDiffOn.smooth_iteratedFDeriv_prodMk_right {f : E × F → G} {S : Set E} {U : Set F}
    (hf : ContDiffOn 𝕜 ∞ f (S ×ˢ U)) (hU : IsOpen U) (r : ℕ) :
    ContDiffOn 𝕜 ∞ (fun p => iteratedFDeriv 𝕜 r (fun w => f (p.1, w)) p.2) (S ×ˢ U) :=
  hf.iteratedFDeriv_prodMk_right hU r (by simp)

end

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {m n : ℕ∞ω} {G : P → E → F} {A : Set P} {V : Set E}

/-- A curried family, differentiated only in its open second factor. -/
theorem ContDiffOn.fderiv_snd
    (hG : ContDiffOn 𝕜 n (Function.uncurry G) (A ×ˢ V))
    (hV : IsOpen V) (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun p : P × E => fderiv 𝕜 (G p.1) p.2) (A ×ˢ V) := by
  exact fun p hp => (hG p hp).fderiv_prodMk_right hp hV hmn

/-- The iterated derivative version for a curried family. -/
theorem ContDiffOn.iteratedFDeriv_snd
    (hG : ContDiffOn 𝕜 n (Function.uncurry G) (A ×ˢ V))
    (hV : IsOpen V) (r : ℕ) (hmn : m + r ≤ n) :
    ContDiffOn 𝕜 m (fun p : P × E => iteratedFDeriv 𝕜 r (G p.1) p.2) (A ×ˢ V) := by
  exact hG.iteratedFDeriv_prodMk_right hV r hmn

/-- The spatial derivatives converge uniformly on compact subsets as the parameter varies. -/
theorem ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_snd
    (hG : ContDiffOn 𝕜 n (Function.uncurry G) (A ×ˢ V))
    (hV : IsOpen V) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (r : ℕ) (hr : r ≤ n) {p : P} (hp : p ∈ A) :
    TendstoUniformlyOn (fun q => iteratedFDeriv 𝕜 r (G q))
      (iteratedFDeriv 𝕜 r (G p)) (𝓝[A] p) K := by
  have hc := (hG.iteratedFDeriv_snd hV r (m := 0) (by simpa using hr)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨W, hW, hsmall⟩ := hK.mem_uniformity_of_prod (f := fun q x => iteratedFDeriv 𝕜 r (G q) x)
    (hc.mono (prod_mono_right hKV)) hp (Metric.dist_mem_uniformity hε)
  filter_upwards [hW] with q hq
  intro x hx
  have hh : dist (iteratedFDeriv 𝕜 r (G q) x) (iteratedFDeriv 𝕜 r (G p) x) < ε :=
    hsmall q hq x hx
  simpa only [dist_comm] using hh
