import ComplexFiberBundle.Geometry.Energy.GaugeDifferential

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, line 2815,
Lemma 6.28, citing CTW25 Lemma 5.19. This is the fixed-reduction gauge
variation step for the isomonodromic lift.

The bundle is presented in reduction frames and the flat connections by
their smooth homotopy-invariant parallel transports. For a matrix A in
pointwise reference frames, `fiberEquiv A` is the equivariant bundle map
on that fiber. `SmoothBetween` tests these maps in the actual smooth
atlas. The final derivative is computed in every D₀-parallel frame.
-/

noncomputable section
open Filter Set Metric TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy

open GaugeVariation

set_option maxHeartbeats 2700000

/-- An isomonodromic family is locally gauge constant after identifying
the reductions. Its connection variation is minus the covariant
differential of the velocity of the resulting gauge transformation. -/
theorem fixedReductionGaugeVariation
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace Plane X] [IsManifold 𝓘(ℝ,Plane) ∞ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {K : Subgroup G} (_hK : IsClosed (K : Set G))
    {I : Set ℝ} (hI : IsOpen I) (_hInterval : Convex ℝ I) (h₀ : 0 ∈ I)
    {J : Type*} (P : ReductionAtlas E X K I J) (D : FlatFamily P)
    (hm : Isomonodromic D) :
    ∃ (r : ℝ) (F u : X → ℝ → G) (ξ : X → G → E),
      0 < r ∧ ball (0 : ℝ) r ⊆ I ∧
      (∀ x, F x 0 = 1 ∧ u x 0 = 1) ∧
      SmoothBetween P (ball 0 r) zeroTime currentTime F ∧
      SmoothBetween P (ball 0 r) currentTime zeroTime (fun x t => (F x t)⁻¹) ∧
      (∀ x t, t ∈ ball (0 : ℝ) r → ∀ g, fiberEquiv (F x t) g ∈ K ↔ g ∈ K) ∧
      SmoothBetween P (ball 0 r) zeroTime zeroTime u ∧
      SmoothBetween P (ball 0 r) zeroTime zeroTime (fun x t => (u x t)⁻¹) ∧
      GaugeIdentity D (ball 0 r) F u ∧
      AdjointSection P ξ ∧
      (∀ x a, HasDerivAt (fun t => unitChart E G (a⁻¹ * u x t * a)) (ξ x a) 0) ∧
      ∀ x a, HasDerivAt (pulledConnection D F x a)
        (-(covariantDifferential D ξ x a)) 0 := by
  obtain ⟨U,hU,hUI,F,hF₀,hFK,hF⟩ := reductionIdentifications P hI h₀
  obtain ⟨V,hV,_,B,hB₀,hB,hparallel⟩ := flatIdentifications D h₀ hm
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hV)
  let W := ball (0 : ℝ) r
  have hWU : W ⊆ U := fun _ ht => (hsub ht).1
  have hWV : W ⊆ V := fun _ ht => (hsub ht).2
  have hWI : W ⊆ I := hWU.trans hUI
  have hW : W ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hr
  let u (x : X) (t : ℝ) := (F x t)⁻¹ * B x t
  have hu₀ (x : X) : u x 0 = 1 := by
    unfold u
    rw [hF₀,hB₀,inv_one,one_mul]
  have hFs := hF.mono hWU
  have hBs := hB.mono hWV
  have hus : SmoothBetween P W zeroTime zeroTime u :=
    hFs.inv.mul hBs (fun _ _ ht => hWI ht)
  have he : GaugeIdentity D W F u := by
    intro t ht x y p
    have h := hparallel p t (hWV ht)
    unfold pullTransport u
    calc
      _ = (B y t)⁻¹ * (D.transport t p * B x t) := by group
      _ = D.transport 0 p := by rw [h]; group
  obtain ⟨hξ,hvelocity,hvariation⟩ := gaugeDifferential D h₀ hW hWI hus hu₀ he
  exact ⟨r,F,u,velocity E u,hr,hWI,fun x => ⟨hF₀ x,hu₀ x⟩,
    hFs,hFs.inv,fun x t _ g => fiberEquiv_reduced (hFK x t) g,
    hus,hus.inv,he,hξ,hvelocity,hvariation⟩

end ComplexFiberBundle.Geometry.Energy
end
