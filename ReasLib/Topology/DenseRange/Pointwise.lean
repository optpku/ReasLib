import Mathlib.Topology.DenseEmbedding

set_option autoImplicit false

/-- Two continuous maps to a Hausdorff space that agree on the image of a map with dense range
are equal. -/
lemma DenseRange.eq {X Y ι} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {e : ι → X}
  (D : DenseRange e) {f g : X → Y} (h : ∀ a, f (e a) = g (e a) := by aesop) (a : Continuous f := by
  fun_prop) (b : Continuous g := by fun_prop) x : f x = g x :=
  congrFun (D.equalizer a b (funext h)) x
