import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import experiment.«optlib-merge».tests.SubgradientViewRecovery
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Bounds.Image
noncomputable section
open Set InnerProductSpace Topology Filter
namespace OptlibRecovery.ImageGraph
open OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x' g' : E} {x g : ℕ → E}

private lemma support_from_source {z v : E} (h : v ∈ SubderivAt f z) :
    ∀y, f z + inner ℝ v (y-z) ≤ f y := by
  have hv : v ∈ innerProductSubdifferentialAt f z := by
    rwa [←SubderivAt_eq]
  have hp := mem_innerProductSubdifferentialAt_iff.mp hv
  have ha : is_subgradient_at (fun y => (f y : EReal)) z
      (toDualMap ℝ E v).toLinearMap := hp
  simpa only [ContinuousLinearMap.coe_coe, toDualMap_apply_apply] using
    (is_subgradient_at_coe_iff f z (toDualMap ℝ E v).toLinearMap).mp ha

lemma inequ₁ (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n)) :
    ∀n, f y ≥ f (x n) + inner ℝ (g n) (y-x n) :=
  fun n => support_from_source (nonempty n) y

lemma inequ₃2' (y : E) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) :
    Tendsto (fun n => inner ℝ (g n) (y-x n)) atTop (𝓝 (inner ℝ g' (y-x'))) :=
  g_converge.inner (x_converge.const_sub y)

lemma fx_BddAbove_tendsto (y : E) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) :
    Tendsto (fun n => f y - inner ℝ (g n) (y-x n)) atTop (𝓝 (f y-inner ℝ g' (y-x'))) :=
  (inequ₃2' y x_converge g_converge).const_sub (f y)

lemma fx_BddAbove' (y : E) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) :
    BddAbove (range (fun n => f y - inner ℝ (g n) (y-x n))) :=
  (fx_BddAbove_tendsto y x_converge g_converge).bddAbove_range

lemma fx_BddAbove'' (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n)) :
    ∀a : ℕ, (f ∘ x) a ≤ f y-inner ℝ (g a) (y-x a) := by
  intro a
  exact le_sub_iff_add_le.mpr (support_from_source (nonempty a) y)

lemma fx_BddAbove (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n))
    (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g')) :
    BddAbove (range (f ∘ x)) :=
  BddAbove.range_mono (fun n => f y-inner ℝ (g n) (y-x n))
    (fx_BddAbove'' y nonempty) (fx_BddAbove' y x_converge g_converge)

private lemma source_limit_support (nonempty : ∀n, g n ∈ SubderivAt f (x n))
    (lscf : LowerSemicontinuous f) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) : g' ∈ SubderivAt f x' := by
  have hp : Tendsto (fun n => (x n, toDualMap ℝ E (g n))) atTop
      (𝓝 (x', toDualMap ℝ E g')) :=
    x_converge.prodMk_nhds (((toDualMap ℝ E).continuous.tendsto g').comp g_converge)
  have he := (isClosed_graph_subdifferentialWithinAt f univ lscf).mem_of_tendsto hp
    (Eventually.of_forall (fun n => show (x n, toDualMap ℝ E (g n)) ∈
      {p : E × StrongDual ℝ E | p.2 ∈ subdifferentialWithinAt f univ p.1} from by
        change toDualMap ℝ E (g n) ∈ subdifferentialWithinAt f univ (x n)
        rw [subdifferentialWithinAt_univ, ←mem_innerProductSubdifferentialAt_iff, ←SubderivAt_eq]
        exact nonempty n))
  rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff, ←subdifferentialWithinAt_univ]
  exact he

lemma inequ₄ (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n))
    (lscf : LowerSemicontinuous f) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) :
    f y ≥ f x' + inner ℝ g' (y-x') :=
  support_from_source (source_limit_support nonempty lscf x_converge g_converge) y

theorem Image_subgradient_closed (nonempty : ∀n, g n ∈ SubderivAt f (x n))
    (lscf : LowerSemicontinuous f) (x_converge : Tendsto x atTop (𝓝 x'))
    (g_converge : Tendsto g atTop (𝓝 g')) : g' ∈ SubderivAt f x' :=
  source_limit_support nonempty lscf x_converge g_converge
end OptlibRecovery.ImageGraph
