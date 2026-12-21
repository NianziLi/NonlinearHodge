import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalEstimates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- Smooth harmonic map heat flow with its squared spatial and temporal
norms on the open time interval. The identities are pointwise in each
pair of charts where the map is defined. Only the values of the two
global metric tensors determine the two Levi-Civita connections. -/
structure MetricHeatFlow (g : X → Bil E) (h : Y → Bil F) (u : X × ℝ → Y)
    (a b : X × ℝ → ℝ) : Prop where
  smooth : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u
    (univ ×ˢ Ioo (-1:ℝ) 1)
  equation : ∀ (x : X) (y : Y) (z : E × ℝ),
    z ∈ (chartAt E x).target ×ˢ Ioo (-1:ℝ) 1 →
    u ((chartAt E x).symm z.1,z.2) ∈ (chartAt F y).source →
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    let v := chartAt F y ∘ u ∘ P
    let G := metricInChart g x
    let D := metricInChart h y
    ∃ c : Fin (Module.finrank ℝ E) → E, SpatialFrame G z.1 c ∧
      fderiv ℝ v z (0,1) =
        ∑ i, covHess (productChristoffel (metricChristoffel G)) (metricChristoffel D)
          v z (c i,0) (c i,0) ∧
      a (P z) = ∑ i, D (v z) (fderiv ℝ v z (c i,0)) (fderiv ℝ v z (c i,0)) ∧
      b (P z) = velocitySquare D v z

variable [MeasurableSpace X] [MeasurableSpace E] {σ : Measure X}
  {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {a b : X × ℝ → ℝ}
  {x : X} {κ : Type*} [Fintype κ]
  (A : VolumeChart X E (Fin (Module.finrank ℝ E)) σ x)
  (T : ∀ y : Y, TargetChart Y F κ y)

private theorem smoothPullback (H : MetricHeatFlow g h u a b)
    (hc : A.c = chartAt E x) {z : E × ℝ}
    (hz : z ∈ A.c.target ×ˢ Ioo (-1:ℝ) 1) :
    ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (u ∘ pullback A) z := by
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.c.symm z.1 := by
    have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.c.symm A.c.target := by
      rw [hc]
      exact contMDiffOn_chart_symm
    exact hs.contMDiffAt (A.c.open_target.mem_nhds hz.1)
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have h₃ : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (pullback A z) :=
    H.smooth.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hz.2⟩)
  exact h₃.comp z ((he.comp z h₁).prodMk h₂)

private theorem heatPatch (H : MetricHeatFlow g h u a b)
    (hc : A.c = chartAt E x) (hg : A.S.g = metricInChart g x)
    (hΓ : A.S.Γ = metricChristoffel (metricInChart g x))
    (hd : ∀ y, (T y).d = chartAt F y) (hh : ∀ y, (T y).h = metricInChart h y)
    (hΛ : ∀ y, (T y).Λ = metricChristoffel (metricInChart h y))
    {p : E × ℝ} (hp : p ∈ A.c.target ×ˢ Ioo (-1:ℝ) 1) :
    Nonempty (InCoordinates A T u a b p) := by
  let y := u (pullback A p)
  let D := T y
  let v := rep A T u p
  let W := A.c.target ×ˢ Ioo (-1:ℝ) 1
  let U := W ∩ (u ∘ pullback A) ⁻¹' D.d.source
  have hU : U ∈ 𝓝 p := inter_mem ((A.c.open_target.prod isOpen_Ioo).mem_nhds hp)
    ((smoothPullback A H hc hp).continuousAt (D.d.open_source.mem_nhds D.center))
  obtain ⟨V,hV,I,hI,hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V',hv,ho,hp₁⟩ := mem_nhds_iff.mp hV
  obtain ⟨I',hi,hoi,hp₂⟩ := mem_nhds_iff.mp hI
  have sub : V' ×ˢ I' ⊆ U := (Set.prod_mono hv hi).trans hsub
  have eq (z : E × ℝ) (hz : z ∈ U) :
      ∃ c : Fin (Module.finrank ℝ E) → E, SpatialFrame A.S.g z.1 c ∧
        fderiv ℝ v z (0,1) = ∑ i, covHess (productChristoffel A.S.Γ) D.Λ
          v z (c i,0) (c i,0) ∧
        a (pullback A z) = ∑ i, D.h (v z) (fderiv ℝ v z (c i,0)) (fderiv ℝ v z (c i,0)) ∧
        b (pullback A z) = velocitySquare D.h v z := by
    have h₁ : z ∈ (chartAt E x).target ×ˢ Ioo (-1:ℝ) 1 := by rw [← hc]; exact hz.1
    have h₂ : u ((chartAt E x).symm z.1,z.2) ∈ (chartAt F y).source := by
      rw [← hc,← hd]; exact hz.2
    have hv : v = chartAt F y ∘ u ∘ (fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)) := by
      rw [← hc,← hd]; rfl
    have hw : pullback A z = ((chartAt E x).symm z.1,z.2) := by rw [← hc]; rfl
    rw [hv, hw, hg, hΓ, show D.h = _ from hh y, show D.Λ = _ from hΛ y]
    exact H.equation x y z h₁ h₂
  have hs : V' ⊆ A.S.U := by
    rw [A.coord]
    exact fun z hz => (sub (a := (z,p.2)) ⟨hz,hp₂⟩).1.1
  obtain ⟨e,he⟩ := A.S.basis p.1 (hs hp₁)
  refine ⟨⟨V',I',ho,hoi,⟨hp₁,hp₂⟩,hs,fun z hz => (sub hz).2,?_,e,he,?_,?_,?_⟩⟩
  · intro z hz
    have hx := sub hz
    have ht : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ D.d D.d.source := by
      rw [show D.d = _ from hd y]
      exact contMDiffOn_chart
    have h₁ := ht.contMDiffAt (D.d.open_source.mem_nhds hx.2)
    have h₂ := h₁.comp z (smoothPullback A H hc hx.1)
    have h₃ : ContDiffAt ℝ ∞ v z := contMDiffAt_iff_contDiffAt.mp h₂
    exact (h₃.of_le (by simp)).contDiffWithinAt
  · intro z hz
    obtain ⟨c,hc',hf,_⟩ := eq z (sub hz)
    exact ⟨c,hc',hf⟩
  · filter_upwards [(ho.prod hoi).mem_nhds (show p ∈ V' ×ˢ I' from ⟨hp₁,hp₂⟩)] with z hz
    obtain ⟨c,hc',_,ha,_⟩ := eq z (sub hz)
    have hinv := hc'.metricInvertible (A.S.hs _ (hs hz.1))
    exact ha.trans (spatialTrace_eq_frame A.S.g p.1 e
      (spatialPair D.h v (spatialDifferential v)) z c
      (A.S.hs _ (hs hp₁)) he hc' hinv).symm
  · filter_upwards [hU] with z hz
    obtain ⟨_,_,_,_,hb⟩ := eq z hz
    exact hb

variable {w : ℕ → X × ℝ → Y} {e q : ℕ → X × ℝ → ℝ}

/-- Convert the heat equation for one pair of global Riemannian metrics
to the open cylinders used in the local Bochner estimates. -/
def metricHeatSequence
    (A : ∀ x : X, VolumeChart X E (Fin (Module.finrank ℝ E)) σ x)
    (T : ∀ y : Y, TargetChart Y F (Fin (Module.finrank ℝ F)) y)
    (H : ∀ j, MetricHeatFlow g h (w j) (e j) (q j))
    (hc : ∀ x, (A x).c = chartAt E x) (hg : ∀ x, (A x).S.g = metricInChart g x)
    (hΓ : ∀ x, (A x).S.Γ = metricChristoffel (metricInChart g x))
    (hd : ∀ y, (T y).d = chartAt F y) (hh : ∀ y, (T y).h = metricInChart h y)
    (hΛ : ∀ y, (T y).Λ = metricChristoffel (metricInChart h y)) :
    HeatSequence A T w e q where
  patch x j _ hp := Classical.choice (heatPatch (A x) T (H j)
    (hc x) (hg x) (hΓ x) hd hh hΛ hp)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
