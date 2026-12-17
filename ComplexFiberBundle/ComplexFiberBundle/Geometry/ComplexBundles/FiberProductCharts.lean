import ComplexFiberBundle.Geometry.ComplexBundles.FiberProductSplitting

/-! # Local trivializations and the Kodaira–Spencer class -/

noncomputable section
open CategoryTheory TopologicalSpace Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

variable (s : S) (anchor : Atlas.Fiber f s)
local notation "F" => TopCat.of (Atlas.Fiber f s)


omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
/-- Charts constructed from a common product trivialization over a
neighborhood of the fiber satisfy the product-transition criterion.
The fiber factor can be any complex manifold and can require many charts. -/
theorem productChartsAlong_of_trivialization {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    (e : OpenPartialHomeomorph X (S × Y))
    (cover : ∀ x : Atlas.Fiber f s, x.val ∈ e.source)
    (c : ι → OpenPartialHomeomorph Y V) (charts : ∀ i, c i ∈ atlas V Y)
    (vertical : ∀ i (x : X), x ∈ e.source → x ∈ U.U i →
      (e x).2 ∈ (c i).source ∧ (k.chart i x).2 = c i (e x).2) :
    ProductChartsAlong (k := k) s := by
  intro x i j hi hj
  have hx := cover x
  obtain ⟨hsi, ei⟩ := vertical i x.val hx hi
  obtain ⟨hsj, _⟩ := vertical j x.val hx hj
  refine ⟨c j ∘ (c i).symm, ?_, ?_⟩
  · rw [ei]
    have hjd := mdifferentiableAt_atlas (I := 𝓘(ℂ,V)) (charts j) hsj
    have hid := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,V)) (charts i) ((c i).map_source hsi)
    have h := (c i).left_inv hsi
    rw [← h] at hjd
    exact mdifferentiableAt_iff_differentiableAt.mp (hjd.comp _ hid)
  · filter_upwards [e.open_source.mem_nhds hx, (U.U i).isOpen.mem_nhds hi,
      (U.U j).isOpen.mem_nhds hj] with y hy yi yj
    obtain ⟨hyi, ef⟩ := vertical i y hy yi
    simpa [Function.comp_apply, ef, (c i).left_inv hyi] using (vertical j y hy yj).2

/-- The local product vanishing statement in the intrinsic tangent-sheaf
cohomology of the fiber. A trivialization induces a common fiber factor for
the adapted charts; no compactness of the fiber is needed. -/
theorem intrinsicKodairaSpencerAt_eq_zero_of_trivialization
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    (e : OpenPartialHomeomorph X (S × Y))
    (cover : ∀ x : Atlas.Fiber f s, x.val ∈ e.source)
    (c : ι → OpenPartialHomeomorph Y V) (charts : ∀ i, c i ∈ atlas V Y)
    (vertical : ∀ i (x : X), x ∈ e.source → x ∈ U.U i →
      (e x).2 ∈ (c i).source ∧ (k.chart i x).2 = c i (e x).2)
    (v : TangentSpace 𝓘(ℂ,B) s) :
    C.intrinsicKodairaSpencerAt s anchor v = 0 :=
  C.intrinsicKodairaSpencerAt_eq_zero_of_productCharts s anchor
    (productChartsAlong_of_trivialization s e cover c charts vertical) v

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
