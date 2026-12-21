import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatContinuation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalEvolution
noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic CompactRealFormMetricDescent
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
variable {D E Y F S Γ : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [Group Γ] [MulAction Γ D]

open HeatContinuation
variable {g : D → Bil E} {m : Y → Bil F} {π : D → S} {L : Γ → Y → Y}
    {U₀ : D → Y} {T : ℝ}

/-- Time translation intertwines both the differential and the second differential. -/
private lemma translate_d {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (v : E × ℝ → V) (p : E × ℝ) :
    fderiv ℝ (fun w : E × ℝ => v (w.1,w.2+r)) p = fderiv ℝ v (p.1,p.2+r) := by
  have eq : (fun w : E × ℝ => v (w.1,w.2+r)) = fun w => v (w + (0,r)) := by
    funext w
    change _ = v (w.1 + 0,w.2+r)
    rw [add_zero]
  rw [eq, fderiv_comp_add_right]
  change fderiv ℝ v (p.1 + 0,p.2+r) = _
  rw [add_zero]

private theorem translate_flow {u : D × ℝ → Y} {a b : D × ℝ → ℝ} {I J : Set ℝ}
    (H : MetricHeatFlowOn g m u a b I) (ho : IsOpen I)
    (r : ℝ) (hr : ∀ t ∈ J, t+r ∈ I) :
    MetricHeatFlowOn g m (fun z => u (z.1,z.2+r))
      (fun z => a (z.1,z.2+r)) (fun z => b (z.1,z.2+r)) J := by
  refine ⟨?_,?_⟩
  · intro z hz
    have hs : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞
        (fun p : D × ℝ => (p.1,p.2+r)) :=
      contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
    exact ((H.smooth.contMDiffAt ((isOpen_univ.prod ho).mem_nhds
      ⟨mem_univ _,hr _ hz.2⟩)).comp z (hs z)).contMDiffWithinAt
  intro x y z hz hy
  let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
  let v := chartAt F y ∘ u ∘ P
  let f := fun w : E × ℝ => v (w.1,w.2+r)
  let G := metricInChart g x
  let H' := metricInChart m y
  let z' := (z.1,z.2+r)
  obtain ⟨c,hc,he,ha,hb⟩ := H.equation x y z' ⟨hz.1,hr _ hz.2⟩ hy
  have hd : fderiv ℝ f z = fderiv ℝ v z' := translate_d r v z
  have hdd : fderiv ℝ (fderiv ℝ f) z = fderiv ℝ (fderiv ℝ v) z' := by
    rw [show fderiv ℝ f = fun w : E × ℝ => fderiv ℝ v (w.1,w.2+r) from funext (translate_d r v)]
    exact translate_d r (fderiv ℝ v) z
  refine ⟨c,hc,?_,?_,?_⟩
  · change fderiv ℝ f z (0,1) = ∑ i, covHess (productChristoffel (metricChristoffel G))
      (metricChristoffel H') f z (c i,0) (c i,0)
    simp only [covHess,hd,hdd]
    exact he
  · change _ = ∑ i, H' (f z) (fderiv ℝ f z (c i,0)) (fderiv ℝ f z (c i,0))
    rw [hd]
    exact ha
  · change _ = H' (f z) (fderiv ℝ f z (0,1)) (fderiv ℝ f z (0,1))
    rw [hd]
    exact hb

/-- Restart at an arbitrary real time, at most T units ahead. -/
theorem LocalEvolution.restart (h : LocalEvolution π L g m U₀ T)
    (s s' : ℝ) (ht : s' ≤ s+T) :
    ∃ v : ℝ → Slice D S Y, Solves g m π (fun γ x => γ • x) L v (Ioo s s') ∧
      ContinuousOn (fun z : D × ℝ => (v z.2).map z.1) (univ ×ˢ Ico s s') ∧
      ∀ x, (v s).map x = U₀ x := by
  obtain ⟨u,e,q,H,he,he₀,hq₀,hc⟩ := h
  let w : ℝ → Slice D S Y := fun t =>
    ⟨fun x => u (x,t+ -s), fun b => e (b,t+ -s), fun b => q (b,t+ -s)⟩
  let v : ℝ → Slice D S Y := fun t =>
    ⟨fun x => if t+ -s = 0 then U₀ x else u (x,t+ -s), (w t).energy, (w t).speed⟩
  have hI : ∀ t ∈ Ioo s s', t+ -s ∈ Ioo 0 T := by
    rintro t ⟨h₁,h₂⟩
    constructor <;> linarith
  have hw : Solves g m π (fun γ x => γ • x) L w (Ioo s s') := by
    exact ⟨translate_flow H isOpen_Ioo (-s) hI,
      fun t h' => ⟨fun γ x => he γ x _ (hI t h'),fun b => ⟨he₀ _,hq₀ _⟩⟩⟩
  refine ⟨v,solves_of_near ?_,?_,fun x => by simp [v]⟩
  · intro t h'
    refine ⟨w,_,isOpen_Ioo,h',?_,hw⟩
    filter_upwards [isOpen_Ioo.mem_nhds h'] with r hr
    simp only [v, w, ite_eq_right (ne_of_gt (hI r hr).1)]
  · refine hc.comp (f := fun z : D × ℝ => (z.1,z.2+ -s))
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn ?_
    rintro z ⟨_,hz,hz'⟩
    exact ⟨mem_univ _,show 0 ≤ z.2+ -s by linarith,show z.2+ -s < T by linarith⟩

section Global
open NonlinearHodge.PaperGeometry.Suspension LiftedSource Hadamard.GeodesicallyComplete
universe u
variable {B : ComplexManifold.{u}} {X : Type u} [TopologicalSpace X] {p : X → B.carrier}
    [NormedSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model] [CompactSpace B.carrier]
    {k : X → Bil B.model} [MulAction Γ X]
    [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y]

local instance restartGlobalDim : FiniteDimensional ℝ B.model :=
  FiniteDimensional.trans ℝ ℂ B.model

/-- The only PDE input is a short-time solution from a smooth reference map
and short-time solutions from interior slices, uniform on bounded data. -/
theorem solve_of_local_evolutions
    (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (tr : ∀ x y, p x = p y → ∃ γ : Γ, γ • x = y)
    (inv : ∀ γ u v, Hadamard.GeodesicallyComplete.D m (L γ u,L γ v) =
      Hadamard.GeodesicallyComplete.D m (u,v))
    (hc : Hadamard.GeodesicallyComplete m) (hn : Hadamard.NPC m)
    {f : X → Y} :
    letI : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
    letI := realManifold (S := B) hp
    IsSmoothRiemannianMetric B.model k →
    (∃ b : ℝ, 0 < b ∧ LocalEvolution p L k m f b) →
    (∀ f₀ : X → Y, ContMDiff 𝓘(ℝ,B.model) 𝓘(ℝ,F) ∞ f₀ →
      (∀ γ x, f₀ (γ • x) = L γ (f₀ x)) →
      ∀ M : ℝ, 0 ≤ M → ∃ ε : ℝ, 0 < ε ∧
        ∀ (u : X × ℝ → Y) (e q : B.carrier × ℝ → ℝ) (I : Set ℝ) (s : ℝ),
        IsOpen I → s ∈ I →
        MetricHeatFlowOn k m u (fun z => e (p z.1,z.2)) (fun z => q (p z.1,z.2)) I →
        (∀ γ x t, t ∈ I → u (γ • x,t) = L γ (u (x,t))) →
        (∀ y, e (y,s) ≤ M ∧ q (y,s) ≤ M) →
        (∀ x, distance m (u (x,s)) (f₀ x) ≤ M) →
        ∀ T : ℝ, 0 < T → T ≤ ε → LocalEvolution p L k m (fun x => u (x,s)) T) →
    ∃ (u : X × ℝ → Y) (e q : B.carrier × ℝ → ℝ),
      (∀ r : ℝ, 1 < r → MetricHeatFlow k m (fun z => u (z.1,z.2+r))
        (fun z => e (p z.1,z.2+r)) (fun z => q (p z.1,z.2+r))) ∧
      (∀ (γ : Γ) x t, 0 < t → u (γ • x,t) = L γ (u (x,t))) ∧
      (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) ∧
      MetricHeatFlowOn k m u (fun z => e (p z.1,z.2)) (fun z => q (p z.1,z.2)) (Ioi 0) ∧
      ContinuousOn u (univ ×ˢ Ici 0) ∧ ∀ x, u (x,0) = f x := by
  let : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,B.model) ∞ X := realManifold (S := B) hp
  rintro hk ⟨b,hb,hf⟩ hloc
  obtain ⟨seed,hseed,cs,hs⟩ := hf.restart 0 b (by simp)
  let a := b / 2
  have ha : a ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  have hsm : ContMDiff 𝓘(ℝ,B.model) 𝓘(ℝ,F) ∞ (seed a).map := by
    have H : ContMDiff 𝓘(ℝ,B.model) ((𝓘(ℝ,B.model)).prod 𝓘(ℝ,ℝ)) ∞
        (fun x : X => (x,a)) := contMDiff_id.prodMk contMDiff_const
    intro x
    exact (hseed.1.smooth.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ x,ha⟩)).comp x (H x)
  have hglobal := global_of_uniform_restart (B := B) (l := fun (γ : Γ) x => γ • x)
    (r := L) hp onto tr inv hc hn ha hk hseed
  obtain ⟨w,heq,hw⟩ := hglobal (by
    intro M hM
    obtain ⟨ε,hε,he⟩ := hloc _ hsm (hseed.2 a ha).1 M hM
    refine ⟨ε,hε,?_⟩
    intro z T s s' hz hsT hs' hle hden hD
    have hsol := he (fun v => (z v.2).map v.1) (fun v => (z v.2).energy v.1)
      (fun v => (z v.2).speed v.1) (Ioo 0 T) s isOpen_Ioo hsT hz.1
      (fun γ x t h => (hz.2 t h).1 γ x) hden hD (s'-s) (sub_pos.mpr hs') (by linarith)
    exact hsol.restart s s' (by linarith))
  let v : ℝ → Slice X B.carrier Y := fun t => if 0 < t then w t else ⟨(seed 0).map,fun _ => 0,fun _ => 0⟩
  have hv : Solves k m p (fun (γ : Γ) x => γ • x) L v (Ioi 0) := by
    apply solves_of_near
    intro t ht
    refine ⟨w,_,isOpen_Ioi,ht,?_,hw⟩
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    exact ite_eq_left (show 0 < r from hr)
  have hv₀ : (v 0).map = (seed 0).map := by simp [v]
  have hnn : ∀ t y, 0 ≤ (v t).energy y ∧ 0 ≤ (v t).speed y := by
    intro t y
    by_cases ht : 0 < t
    · exact (hv.2 t ht).2 y
    · simp [v,ht]
  refine ⟨fun z => (v z.2).map z.1, fun z => (v z.2).energy z.1,
    fun z => (v z.2).speed z.1, ?_,fun γ x t ht => (hv.2 t ht).1 γ x,
    fun z => (hnn z.2 z.1).1,fun z => (hnn z.2 z.1).2,hv.1,?_,?_⟩
  · intro r hr
    exact hv.1.shift isOpen_Ioi r (by
      rintro t ⟨h₁,_⟩
      exact show 0 < t+r by linarith)
  · rintro ⟨x,t⟩ ⟨_,ht⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl|ht'
    · have hc₀ := cs (x,0) ⟨mem_univ _,le_rfl,hb⟩
      have hmem : univ ×ˢ Ico (0:ℝ) b ∈ 𝓝[univ ×ˢ Ici (0:ℝ)] (x,0) := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          ((continuous_snd.tendsto (x,(0:ℝ))).eventually (gt_mem_nhds hb))] with z hz hz'
        exact ⟨hz.1,hz.2,hz'⟩
      refine (hc₀.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hmem] with z hz
        rcases eq_or_lt_of_le hz.2.1 with e|h
        · rw [← e,hv₀]
        · rw [show v z.2 = w z.2 from ite_eq_left h,heq ⟨h,hz.2.2⟩]
      · exact congrFun hv₀ x
    · exact (hv.1.smooth.continuousOn.continuousAt (x := (x,t))
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x,ht'⟩)).continuousWithinAt
  · intro x
    change (v 0).map x = _
    rw [hv₀,hs]

end Global

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
