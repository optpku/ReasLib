import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Calculus.Gradient.Quadratic

noncomputable section
open Set InnerProductSpace

-- The inverse support theorem works without any norm or topology.
example {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Module.Dual ℝ E) (c : ℝ)
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s (fun x ↦ L x + c) := by
  apply convexOn_of_forall_linear_support (g := fun _ ↦ L) hs
  intro x _ y _
  simp only [map_sub]
  linarith

-- A stationary derivative on the boundary of a convex domain gives a constrained minimum.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} (hc : ConvexOn ℝ s f)
    (hx : x ∈ s) (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : IsMinOn f s x := by
  intro y hy
  simpa using hc.firstOrder_of_hasFDerivAt hd hx hy

-- Strict convexity forces distinct derivatives, even without Hilbert structure.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {s : Set E}
    (hs : StrictConvexOn ℝ s f) (hd : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    InjOn f' s := by
  intro x hx y hy he
  by_contra hne
  have hp := (strictConvexOn_iff_strictMono_fderiv hs.1 hd).mp hs x hx y hy hne
  simp [he] at hp

-- A positive quadratic recovers strict convexity in an arbitrary real Hilbert space.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E) : StrictConvexOn ℝ univ (fun x ↦ ‖x - a‖ ^ 2) := by
  apply (strictConvexOn_iff_strictMono_fderiv convex_univ
    (f' := fun x ↦ toDual ℝ E ((2 : ℝ) • (x - a)))
    (fun x _ ↦ by simpa using (hasGradientAt_const_mul_norm_sub_sq 1 a x).hasFDerivAt)).mpr
  intro x _ y _ hne
  simp only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    real_inner_smul_left]
  have hp : 0 < inner ℝ (x - y) (x - y) := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have he : (x - a) - (y - a) = x - y := by abel
  have hi : inner ℝ (x - a) (x - y) - inner ℝ (y - a) (x - y) =
      inner ℝ (x - y) (x - y) := by rw [← inner_sub_left, he]
  linarith

-- The pointwise support API applies with no derivative assumption at other points.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x y : E} {d : E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ s f) (hd : HasFDerivAt f d x) (hx : x ∈ s) (hy : y ∈ s)
    (hdir : 0 ≤ d (y - x)) : f x ≤ f y := by
  have h := hf.firstOrder_of_hasFDerivAt hd hx hy
  linarith

-- A gradient consumer uses exactly the same FDeriv public interface, with a zero direction allowed.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {x : E} {g : E} (hf : ConvexOn ℝ s f)
    (hd : HasGradientAt f g x) (hx : x ∈ s) : f x + inner ℝ g (x - x) ≤ f x :=
  hf.firstOrder_of_hasFDerivAt hd.hasFDerivAt hx hx
