import ComplexFiberBundle.Analysis.HarmonicMaps.RiemannianJacobiComparison
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothLocalFlowInRealCoordinates
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.ODE.ExistUnique
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [I.Boundaryless]


lemma chart_solution_agrees
    {b : N} {X : F → F} (hX : ContDiffOn ℝ ∞ X (extChartAt I b).target)
    {z : ℝ → N} (hz : Continuous z)
    (hd : ∀ t, z t ∈ (extChartAt I b).source →
      HasDerivAt (extChartAt I b ∘ z) (X (extChartAt I b (z t))) t)
    {w : ℝ → F} {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (hw : ∀ t ∈ J, w t ∈ (extChartAt I b).target ∧ HasDerivAt w (X (w t)) t)
    (h0 : (0:ℝ) ∈ J) (hinit : z 0 = (extChartAt I b).symm (w 0)) :
    ∀ t ∈ J, z t = (extChartAt I b).symm (w t) := by
  let e := extChartAt I b
  let A : Set ℝ := {t | t ∈ J ∧ z t = e.symm (w t)}
  let B : Set ℝ := {t | t ∈ J ∧ z t ≠ e.symm (w t)}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, he⟩
    have hm : z t ∈ e.source := he.symm ▸ e.map_target (hw t ht).1
    have he' : (e ∘ z) t = w t := by
      rw [Function.comp_apply,he,e.right_inv (hw t ht).1]
    have ho' : IsOpen e.source := by
      change IsOpen (extChartAt I b).source
      rw [extChartAt_source]
      exact (chartAt H b).open_source
    have hs := hz.continuousAt.preimage_mem_nhds (ho'.mem_nhds hm)
    have hw' := (hw t ht).2.continuousAt
    have hX' := hX.contDiffAt ((isOpen_extChartAt_target b).mem_nhds (hw t ht).1)
    obtain ⟨K,U,hU,hL⟩ := (hX'.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    have hu : U ∈ 𝓝 ((e ∘ z) t) := he'.symm ▸ hU
    have heq : e ∘ z =ᶠ[𝓝 t] w := by
      apply ODE_solution_unique_of_eventually (s := fun _ => U) (v := fun _ => X)
        (Eventually.of_forall fun _ => hL) _ _ he'
      · filter_upwards [hs,(hd t hm).continuousAt.preimage_mem_nhds hu] with r hr hr'
        exact ⟨hd r hr,hr'⟩
      · filter_upwards [ho.mem_nhds ht,hw'.preimage_mem_nhds hU] with r hr hr'
        exact ⟨(hw r hr).2,hr'⟩
    filter_upwards [ho.mem_nhds ht,hs,heq] with r hr hm' heq'
    exact ⟨hr,by rw [← heq',Function.comp_apply,e.left_inv hm']⟩
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, he⟩
    have hC : ContinuousAt (fun r => (z r,e.symm (w r))) t :=
      hz.continuousAt.prodMk ((continuousAt_extChartAt_symm'' (hw t ht).1).comp
        (hw t ht).2.continuousAt)
    have hne : (z t, e.symm (w t)) ∈ (Set.diagonal N)ᶜ := he
    filter_upwards [ho.mem_nhds ht,
      hC.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with r hr hr'
    exact ⟨hr,hr'⟩
  have hcover : J ⊆ A ∪ B := by
    intro r hr
    by_cases e' : z r = e.symm (w r)
    · exact Or.inl ⟨hr,e'⟩
    · exact Or.inr ⟨hr,e'⟩
  intro t ht
  by_contra hne
  obtain ⟨r,_,ha,hb⟩ := hc A B hA hB hcover
    ⟨0,h0,h0,hinit⟩ ⟨t,ht,ht,hne⟩
  exact hb.2 ha.2

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [I.Boundaryless]

variable [FiniteDimensional ℝ F] [IsManifold I ∞ N]


lemma eventually_smooth_flow
    (b : N) {X : F → F} (hX : ContDiffOn ℝ ∞ X (extChartAt I b).target)
    (φ : ℝ → N → N) (hz : ∀ y, Continuous (fun t => φ t y))
    (h0 : ∀ y, φ 0 y = y)
    (hd : ∀ y t, φ t y ∈ (extChartAt I b).source →
      HasDerivAt (extChartAt I b ∘ (fun r => φ r y)) (X (extChartAt I b (φ t y))) t) :
    ∀ᶠ p in 𝓝 ((0:ℝ),b), ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞ (Function.uncurry φ) p := by
  let e := extChartAt I b
  have ho : IsOpen e.target := isOpen_extChartAt_target b
  obtain ⟨ε,D,ψ,hε,hD,hb,_,hmap,hψ,hsol⟩ :=
    ComplexFiberBundle.Geometry.HodgeVariation.exists_smooth_autonomous_local_flow
      e.target ho X hX (e b) (e.map_source (mem_extChartAt_source b))
  let W := Ioo (-ε) ε ×ˢ D
  have hopen : IsOpen W := isOpen_Ioo.prod hD
  let f : ℝ × N → ℝ × F := fun p => (p.1,e p.2)
  have hf (p : ℝ × N) (hp : p.2 ∈ e.source) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ × F) ∞ f p := by
    change p.2 ∈ (extChartAt I b).source at hp
    rw [extChartAt_source] at hp
    have he : ContMDiffAt I 𝓘(ℝ,F) ∞ e p.2 := contMDiffAt_extChartAt' hp
    exact contMDiffAt_fst.prodMk_space (he.comp p contMDiffAt_snd)
  have hJ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hev : ∀ᶠ p in 𝓝 ((0:ℝ),b), p.2 ∈ e.source ∧ f p ∈ W := by
    have hc := (hf (0,b) (mem_extChartAt_source b)).continuousAt
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) b),
      hc.preimage_mem_nhds (hopen.mem_nhds (show f (0,b) ∈ W from ⟨hJ,hb⟩))]
      with p hp hm
    exact ⟨hp,hm⟩
  filter_upwards [hev.eventually_nhds] with p hp
  have h := hp.self_of_nhds
  have hw := hmap h.2
  have hi : ContMDiffAt 𝓘(ℝ,F) I ∞ e.symm (ψ (f p)) :=
    (contMDiffOn_extChartAt_symm b).contMDiffAt (ho.mem_nhds hw)
  have hy := (hψ.contDiffAt (hopen.mem_nhds h.2)).contMDiffAt
  apply (hi.comp p (hy.comp p (hf p h.1))).congr_of_eventuallyEq
  filter_upwards [hp] with q hq
  obtain ⟨hinit,hder,_⟩ := hsol (e q.2) hq.2.2
  apply chart_solution_agrees hX (hz q.2) (hd q.2) (w := fun r => ψ (r,e q.2))
    isOpen_Ioo isPreconnected_Ioo _ hJ _ q.1 hq.2.1
  · intro r hr
    exact ⟨hmap ⟨hr,hq.2.2⟩,hder r hr⟩
  · rw [h0,hinit,e.left_inv hq.1]

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [I.Boundaryless]

variable [FiniteDimensional ℝ F] [IsManifold I ∞ N]


omit [T2Space N] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold I ∞ N] in
lemma smooth_global_flow
    (φ : ℝ → N → N) (hz : ∀ y, Continuous (fun t => φ t y))
    (h0 : ∀ y, φ 0 y = y)
    (ha : ∀ t u y, φ (t + u) y = φ t (φ u y))
    (he : ∀ b : N, ∀ᶠ p in 𝓝 ((0:ℝ),b),
      ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞ (Function.uncurry φ) p) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (Function.uncurry φ) := by
  have hf (t : ℝ) (y : N) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞ (Function.uncurry φ) (t,y) →
      ContMDiffAt I I ∞ (φ t) y := by
    intro h
    exact h.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hs (y : N) (s : ℝ) : ContMDiffAt I I ∞ (φ s) y := by
    let P := fun a b : ℝ => ContMDiffAt I I ∞ (φ (b-a)) (φ a y)
    have near (a : ℝ) : ∀ᶠ b in 𝓝 a, P a b ∧ P b a := by
      have hp : Tendsto (fun b => (b-a,φ a y)) (𝓝 a) (𝓝 (0,φ a y)) := by
        simpa using ((continuousAt_id.sub (continuousAt_const (y:=a))).prodMk
          (continuousAt_const (y:=φ a y)) (x:=a)).tendsto
      have hq : Tendsto (fun b => (a-b,φ b y)) (𝓝 a) (𝓝 (0,φ a y)) := by
        simpa using (((continuousAt_const (y:=a)).sub continuousAt_id).prodMk
          ((hz y).continuousAt (x:=a))).tendsto
      filter_upwards [hp.eventually (he (φ a y)),hq.eventually (he (φ a y))] with b hb hc
      exact ⟨hf _ _ hb,hf _ _ hc⟩
    have ht : IsTrans ℝ P := by
      constructor
      intro a b c h k
      have hh : ContMDiffAt I I ∞ (φ (c-b)) (φ (b-a) (φ a y)) := by
        rw [← ha, sub_add_cancel]
        exact k
      have heq : φ (c-a) = φ (c-b) ∘ φ (b-a) := by
        funext r
        rw [Function.comp_apply, ← ha, sub_add_sub_cancel]
      change ContMDiffAt I I ∞ (φ (c-a)) (φ a y)
      rw [heq]
      exact hh.comp _ h
    have h := PreconnectedSpace.induction₂' P near ht 0 s
    simpa [P,h0] using h
  rintro ⟨s,y⟩
  let f : ℝ × N → ℝ × N := fun p => (p.1-s,φ s p.2)
  have hs' : ContDiffAt ℝ ∞ (fun t : ℝ => t-s) s := contDiffAt_id.sub contDiffAt_const
  have hg : ContMDiffAt (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ f (s,y) :=
    (hs'.contMDiffAt.comp (s,y) contMDiffAt_fst).prodMk
      ((hs y s).comp (s,y) contMDiffAt_snd)
  have h : ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞ (Function.uncurry φ) (f (s,y)) := by
    simpa [f] using (he (φ s y)).self_of_nhds
  apply (h.comp _ hg).congr_of_eventuallyEq
  exact Eventually.of_forall fun p => by
    change φ p.1 p.2 = φ (p.1-s) (φ s p.2)
    rw [← ha, sub_add_cancel]

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

/-- Geodesic completeness in the standard spray formulation. Only
existence of a geodesic through every initial velocity for all time is
required. There is no dependence on the initial data in this condition. -/
def GeodesicallyComplete (g : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ z : TM, ∃ c : ℝ → TM, c 0 = z ∧ IsMIntegralCurve c (geodesicSpray g)

def GeodesicallyComplete.flow (C : GeodesicallyComplete g) (t : ℝ) (z : TM) : TM :=
  (C z).choose t

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma GeodesicallyComplete.start (C : GeodesicallyComplete g) (z : TM) :
    C.flow 0 z = z :=
  (C z).choose_spec.1

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma GeodesicallyComplete.integral (C : GeodesicallyComplete g) (z : TM) :
    IsMIntegralCurve (fun t => C.flow t z) (geodesicSpray g) :=
  (C z).choose_spec.2


omit [FiniteDimensional ℝ E] in
lemma tmHausdorff : T2Space (TangentBundle 𝓘(ℝ,E) M) := by
  refine t2Space_iff_disjoint_nhds.mpr ?_
  intro x y hxy
  by_contra hn
  have h : NeBot (𝓝 x ⊓ 𝓝 y) := by
    rw [neBot_iff]
    exact fun he => hn (disjoint_iff.mpr he)
  have hp (z : TM) : ContinuousAt (fun p : TM => p.1) z := by
    have h' : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
        (fun p : TM => p.1) z := by
      open Bundle FiberBundle VectorBundle in
        exact contMDiffAt_proj (IB := 𝓘(ℝ,E)) (F := E) (TangentSpace 𝓘(ℝ,E))
    exact h'.continuousAt
  have he : x.1 = y.1 := tendsto_nhds_unique
    ((hp x).tendsto.mono_left (inf_le_left (b := 𝓝 y)))
    ((hp y).tendsto.mono_left inf_le_right)
  let e := extChartAt 𝓘(ℝ,E).tangent x
  have hs : y ∈ (chartAt (ModelProd E E) x).source := by
    have ha : y.1 ∈ (chartAt E x.1).source := he ▸ mem_chart_source E x.1
    exact ⟨ha,ha,Set.mem_univ _⟩
  have h1 : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E × E) ∞ e x := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E × E) ∞ e y := contMDiffAt_extChartAt' hs
  have hs' : y ∈ e.source := by
    change y ∈ (extChartAt 𝓘(ℝ,E).tangent x).source
    rw [extChartAt_source]
    exact hs
  exact hxy (e.injOn (mem_extChartAt_source x) hs' (tendsto_nhds_unique
    (h1.continuousAt.tendsto.mono_left (inf_le_left (b := 𝓝 y)))
    (h2.continuousAt.tendsto.mono_left inf_le_right)))

lemma GeodesicallyComplete.add (C : GeodesicallyComplete g) (h : NPC g) (t u : ℝ) (z : TM) :
    C.flow (t + u) z = C.flow t (C.flow u z) := by
  have : T2Space TM := tmHausdorff
  have hv := (contMDiff_geodesicSpray g h.symm h.pos h.smooth).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  have ha := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv ((C.integral z).comp_add u) (C.integral (C.flow u z)) (by
      simp only [Function.comp_apply,zero_add,C.start])
  exact congrFun ha t

lemma GeodesicallyComplete.smooth (C : GeodesicallyComplete g) (h : NPC g) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E).tangent) 𝓘(ℝ,E).tangent ∞
      (Function.uncurry C.flow) := by
  have : T2Space TM := tmHausdorff
  have hz := fun z => (C.integral z).continuous
  apply smooth_global_flow _ hz C.start (C.add h)
  intro b
  let e := extChartAt 𝓘(ℝ,E).tangent b
  let X := sprayInChart (metricChristoffel (metricInChart g b.1))
  have hbase (z : TM) (hb : z ∈ e.source) : z.1 ∈ (chartAt E b.1).source := by
    change z ∈ (extChartAt 𝓘(ℝ,E).tangent b).source at hb
    rw [extChartAt_source] at hb
    exact hb.1
  have hX : ContDiffOn ℝ ∞ X e.target := by
    intro p hp
    have ha := hbase _ (e.map_target hp)
    have hc : ContDiffAt ℝ ∞ X (e (e.symm p)) :=
      contDiffAt_metricSprayInChart g h.pos ha (h.smooth _ _ ha) (e (e.symm p)).2
    rw [e.right_inv hp] at hc
    exact hc.contDiffWithinAt
  refine eventually_smooth_flow b hX C.flow hz C.start ?_
  intro y t ht
  have hr : Set.range 𝓘(ℝ,E).tangent = Set.univ :=
    Set.eq_univ_of_forall fun p => ⟨⟨p.1,p.2⟩, rfl⟩
  have hd := (hasMFDerivAt_iff_chart_velocity hr ((hz y).continuousAt (x := t))
    (geodesicSpray g (C.flow t y))).mp
    (((C.integral y).isMIntegralCurveAt t).hasMFDerivAt) b ht
  rw [geodesicSpray_inChart g h.symm h.pos h.smooth _ b (hbase _ ht)] at hd
  exact hd

def GeodesicallyComplete.ray (C : GeodesicallyComplete g) (z : TM) (t : ℝ) : M :=
  (C.flow t z).1

def GeodesicallyComplete.endpoint (C : GeodesicallyComplete g) (z : TM) : M :=
  C.ray z 1

lemma GeodesicallyComplete.velocity (C : GeodesicallyComplete g) (h : NPC g) (z : TM) :
    IsVelocityLiftOn (fun t => C.flow t z) univ ∧
      IsMetricGeodesicOn g (C.ray z) univ := by
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E).tangent ∞ (fun t => C.flow t z) :=
    fun t => (C.smooth h (t,z)).comp (f := fun r => (r,z)) t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (isMIntegralCurveOn_geodesicSpray_iff_velocityLift g h.symm h.pos h.smooth
    isOpen_univ _ (hc.of_le (by simp)).contMDiffOn).mp
      ((C.integral z).isMIntegralCurveOn univ)

theorem GeodesicallyComplete.smooth_endpoint (C : GeodesicallyComplete g) (h : NPC g) :
    ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞ C.endpoint := by
  intro z
  have hp : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
      (fun p : TM => p.1) (C.flow 1 z) := by
    open Bundle FiberBundle VectorBundle in
      exact contMDiffAt_proj (IB := 𝓘(ℝ,E)) (F := E) (TangentSpace 𝓘(ℝ,E))
  exact hp.comp z ((C.smooth h (1,z)).comp z (contMDiffAt_const.prodMk contMDiffAt_id))

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
