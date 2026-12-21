import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricFlow
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric

noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic


set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- Smooth harmonic map heat flow with both squared norms on a given time set. -/
structure MetricHeatFlowOn (g : X → Bil E) (h : Y → Bil F) (u : X × ℝ → Y)
    (a b : X × ℝ → ℝ) (I : Set ℝ) : Prop where
  smooth : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I)
  equation : ∀ (x : X) (y : Y) (z : E × ℝ),
    z ∈ (chartAt E x).target ×ˢ I →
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

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Pointwise scalar heat bound in a valid base chart at a given point. -/
def ScalarHeatPoint (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    [IsScalarTower ℝ ℂ S.model] (C : ℝ) (b : S.carrier × ℝ → ℝ) (y : S.carrier) (t : ℝ) : Prop :=
    ∃ (x : S.carrier) (Γ : S.model → S.model →L[ℝ] S.model →L[ℝ] S.model)
      (e : Fin (Module.finrank ℝ S.model) → S.model),
      y ∈ (chartAt S.model x).source ∧
        let B := fun p : S.model × ℝ => b ((chartAt S.model x).symm p.1,p.2)
        let z := (chartAt S.model x y,t)
        ContDiffAt ℝ 2 B z ∧ scalarHeatOperator Γ B z e ≤ C * b (y,t)


section Local
variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {a b : X × ℝ → ℝ}

private def finiteCoordinates (x : X) (p : E × ℝ) : X × ℝ :=
  ((chartAt E x).symm p.1,p.2)

private theorem finiteMetricGerm (hg : IsSmoothRiemannianMetric E g)
    (hn : Hadamard.NPC h) {I₀ : Set ℝ} (hi₀ : IsOpen I₀) (H : MetricHeatFlowOn g h u a b I₀) (x : X) {p : E × ℝ}
    (hp : p ∈ (chartAt E x).target ×ˢ I₀) :
    Nonempty (FlowGerm (sourceOfMetric hg x) F (Fin (Module.finrank ℝ F))
      p (a ∘ finiteCoordinates x) (b ∘ finiteCoordinates x)) := by
  let S := sourceOfMetric hg x
  let P := finiteCoordinates (E := E) x
  let y := u (P p)
  let D := targetOfNPC hn y
  let v := D.d ∘ u ∘ P
  let W := (chartAt E x).target ×ˢ I₀
  have smooth (z : E × ℝ) (hz : z ∈ W) :
      ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (u ∘ P) z := by
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z.1 :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz.1)
    have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst z :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd z :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    have h₃ : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (P z) :=
      H.smooth.contMDiffAt ((isOpen_univ.prod hi₀).mem_nhds ⟨mem_univ _,hz.2⟩)
    exact h₃.comp z ((he.comp z h₁).prodMk h₂)
  let U := W ∩ (u ∘ P) ⁻¹' D.d.source
  have hU : U ∈ 𝓝 p := inter_mem (((chartAt E x).open_target.prod hi₀).mem_nhds hp)
    ((smooth p hp).continuousAt (D.d.open_source.mem_nhds D.center))
  obtain ⟨V,hV,I,hI,hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V',hv,ho,hp₁⟩ := mem_nhds_iff.mp hV
  obtain ⟨I',hi,hoi,hp₂⟩ := mem_nhds_iff.mp hI
  have sub : V' ×ˢ I' ⊆ U := (Set.prod_mono hv hi).trans hsub
  have eq (z : E × ℝ) (hz : z ∈ U) :
      ∃ c : Fin (Module.finrank ℝ E) → E, SpatialFrame S.g z.1 c ∧
        fderiv ℝ v z (0,1) = ∑ i, covHess (productChristoffel S.Γ) D.Λ
          v z (c i,0) (c i,0) ∧
        a (P z) = ∑ i, D.h (v z) (fderiv ℝ v z (c i,0)) (fderiv ℝ v z (c i,0)) ∧
        b (P z) = velocitySquare D.h v z :=
    H.equation x y z hz.1 hz.2
  have hs : V' ⊆ S.U := fun z hz => (sub (a := (z,p.2)) ⟨hz,hp₂⟩).1.1
  have ht (z) (hz : z ∈ U) : v z ∈ D.d.target := D.d.map_source hz.2
  have hpt := ht p (mem_of_mem_nhds hU)
  obtain ⟨e,he⟩ := S.basis p.1 hp.1
  obtain ⟨d,hd⟩ := D.basis _ hpt
  refine ⟨⟨V',I',ho,hoi,hs,⟨hp₁,hp₂⟩,v,D.h,D.Λ,?_,D.hd _ hpt,
    fun z hz => D.torsion _ (ht z (sub hz)),fun z hz => D.metric _ (ht z (sub hz)),
    e,d,he,hd,D.nonpositive hpt,?_,?_,?_⟩⟩
  · intro z hz
    have hx := sub hz
    have hd' : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ D.d D.d.source := contMDiffOn_chart
    have h₁ := hd'.contMDiffAt (D.d.open_source.mem_nhds hx.2)
    have h₂ := h₁.comp z (smooth z hx.1)
    have h₃ : ContDiffAt ℝ ∞ v z := contMDiffAt_iff_contDiffAt.mp h₂
    exact (h₃.of_le (by simp)).contDiffWithinAt
  · intro z hz
    obtain ⟨c,hc,hf,_⟩ := eq z (sub hz)
    exact ⟨c,hc,hf⟩
  · filter_upwards [(ho.prod hoi).mem_nhds (show p ∈ V' ×ˢ I' from ⟨hp₁,hp₂⟩)] with z hz
    obtain ⟨c,hc,_,ha,_⟩ := eq z (sub hz)
    have hinv := hc.metricInvertible (S.hs _ (hs hz.1))
    exact ha.trans (spatialTrace_eq_frame S.g p.1 e
      (spatialPair D.h v (spatialDifferential v)) z c
      (S.hs _ (hs hp₁)) he hc hinv).symm
  · filter_upwards [hU] with z hz
    obtain ⟨_,_,_,_,hb⟩ := eq z hz
    exact hb

end Local

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] [CompactSpace S.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]

local instance finiteBochnerModel : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

/-- A single Ricci constant gives pointwise bounds on every finite time
interval, independently of the solution and the length of the interval. -/
theorem heatFiniteBochner (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil S.model} {h : Y → Bil F} :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g → Hadamard.NPC h →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (u : D × ℝ → Y) (e q : S.carrier × ℝ → ℝ),
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
      ∀ y t, t ∈ Ioo 0 T → ScalarHeatPoint S C e y t ∧ ScalarHeatPoint S 0 q y t := by
  classical
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  intro hg hn
  have localBound (x : S.carrier) : ∃ (O : Set S.carrier) (M : ℝ),
      IsOpen O ∧ x ∈ O ∧ ∀ C, M ≤ C →
      ∀ (T : ℝ) (u : D × ℝ → Y) (e q : S.carrier × ℝ → ℝ),
        MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
        ∀ y ∈ O, ∀ t, t ∈ Ioo 0 T → ScalarHeatPoint S C e y t ∧ ScalarHeatPoint S 0 q y t := by
    obtain ⟨d,rfl⟩ := surj x
    let c := chartAt S.model d
    let b := chartAt S.model (π d)
    let A := sourceOfMetric hg d
    obtain ⟨K,hK,hx,hsub⟩ := exists_compact_subset c.open_target
      (c.map_source (mem_chart_source _ d))
    obtain ⟨M,hM,hRic⟩ := compactRicciLowerBound A.g A.Γ K hK
      (fun x hx => (A.hg.contDiffAt (A.ho.mem_nhds (hsub hx))).continuousAt)
      (fun x hx => A.hd.contDiffAt (A.ho.mem_nhds (hsub hx)))
      (fun x hx => A.basis x (hsub hx))
    let O := b.source ∩ b ⁻¹' interior K
    have ho : IsOpen O := b.isOpen_inter_preimage isOpen_interior
    have h0 : π d ∈ O := by
      refine ⟨mem_chart_source _ _,?_⟩
      change b (π d) ∈ interior K
      rwa [show b (π d) = c d from (chart_eq (S := S) hπ d d).symm]
    refine ⟨O,2 * M,ho,h0,?_⟩
    intro C hMC T u e q H y hy t ht
    let z := (b y,t)
    have hk : b y ∈ K := interior_subset hy.2
    have hp : z ∈ c.target ×ˢ Ioo 0 T := ⟨hsub hk,ht⟩
    obtain ⟨V⟩ := finiteMetricGerm hg hn isOpen_Ioo H d hp
    have hb := V.regular
    have he := V.estimates (C := M) (hRic z.1 hk V.e V.he)
    let f := fun (w : S.carrier × ℝ → ℝ) (p : S.model × ℝ) => w (π (c.symm p.1),p.2)
    have pull (w : S.carrier × ℝ → ℝ) :
        (fun p : S.model × ℝ => w (b.symm p.1,p.2)) =ᶠ[𝓝 z] f w := by
      have hx : z.1 ∈ c.target := hsub hk
      filter_upwards [(continuous_fst.tendsto z) (c.open_target.mem_nhds hx)] with v hv
      unfold f
      rw [chart_symm (S := S) hπ d hv]
    have val : f e z = e (y,t) := by
      refine (pull e).eq_of_nhds.symm.trans ?_
      change e (b.symm (b y),t) = _
      rw [b.left_inv hy.1]
    refine ⟨⟨π d,A.Γ,V.e,hy.1,?_,?_⟩,⟨π d,A.Γ,V.e,hy.1,?_,?_⟩⟩
    · exact (show ContDiffAt ℝ 2 (f e) z from hb.1).congr_of_eventuallyEq (pull e)
    · refine (scalarHeat_congr A.Γ V.e (pull e)).le.trans (he.1.trans ?_)
      change 2 * M * f e z ≤ C * e (y,t)
      rw [← val]
      exact mul_le_mul_of_nonneg_right hMC hb.2.2.1
    · exact (show ContDiffAt ℝ 2 (f q) z from hb.2.1).congr_of_eventuallyEq (pull q)
    · rw [zero_mul]
      exact (scalarHeat_congr A.Γ V.e (pull q)).le.trans he.2
  choose O M h using localBound
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O (fun x => (h x).1)
    (fun x _ => mem_iUnion.mpr ⟨x,(h x).2.1⟩)
  let C := ∑ x ∈ s, |M x|
  refine ⟨C,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro T u e q H y t ht
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hx',hy⟩ := mem_iUnion.mp hx
  have hC : M x ≤ C := (le_abs_self _).trans (Finset.single_le_sum
    (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hx')
  exact (h x).2.2 C hC T u e q H y hy t ht

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
