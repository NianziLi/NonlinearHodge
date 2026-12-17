import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingType

noncomputable section
open Set Filter Metric
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S G Z κ η T W : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Smoothness in both the surface and the parameter, tested by local
extensions to the ambient real coordinate space of the parameters. -/
def JointAt (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) (b : T → W)
    (f : S × T → G) (p : S × T) : Prop :=
  ContinuousAt f p ∧ ∀ i j, p.1 ∈ (D.c i).source → f p ∈ (H.c j).source →
    ∃ u : (Fin 2 → ℝ) × W → Z, ContDiffAt ℝ ∞ u (D.c i p.1,b p.2) ∧
      ∀ᶠ q in 𝓝 p, H.c j (f q) = u (D.c i q.1,b q.2)

variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {b : T → W} {f g : S × T → G} {p : S × T}

omit [Group G] in
theorem JointAt.congr (hf : JointAt D H b f p) (he : g =ᶠ[𝓝 p] f) :
    JointAt D H b g p := by
  refine ⟨hf.1.congr he.symm,?_⟩
  intro i j hi hj
  rw [he.self_of_nhds] at hj
  obtain ⟨u,hu,eu⟩ := hf.2 i j hi hj
  refine ⟨u,hu,?_⟩
  filter_upwards [he,eu] with q hq eq
  rwa [hq]

theorem JointAt.one (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η)
    (b : T → W) (p : S × T) : JointAt D H b (fun _ => 1) p :=
  ⟨continuousAt_const,fun _ j _ _ =>
    ⟨fun _ => H.c j 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩⟩

omit [Group G] in
theorem JointAt.freeze (t₀ : T) (hf : JointAt D H b f (p.1,t₀)) :
    JointAt D H b (fun q => f (q.1,t₀)) p := by
  have hc : ContinuousAt (fun q : S × T => (q.1,t₀)) p :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  refine ⟨hf.1.comp (f := fun q : S × T => (q.1,t₀)) hc,?_⟩
  intro i j hi hj
  obtain ⟨u,hu,eu⟩ := hf.2 i j hi hj
  let v := fun z : (Fin 2 → ℝ) × W => (z.1,b t₀)
  have hv : ContDiffAt ℝ ∞ v (D.c i p.1,b p.2) := contDiffAt_fst.prodMk contDiffAt_const
  exact ⟨u ∘ v,hu.comp (f := v) _ hv,hc.eventually eu⟩

omit [Group G] in
theorem JointAt.slice (hf : JointAt D H b f p) :
    SmoothGroupAt D H (fun y => f (y,p.2)) p.1 := by
  have hc : ContinuousAt (fun y : S => (y,p.2)) p.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨hf.1.comp hc,?_⟩
  intro i j hi hj
  obtain ⟨u,hu,eu⟩ := hf.2 i j hi hj
  let v := fun z : Fin 2 → ℝ => (z,b p.2)
  have hv : ContDiffAt ℝ ∞ v (D.c i p.1) := contDiffAt_id.prodMk contDiffAt_const
  have ht : Tendsto (D.c i).symm (𝓝 (D.c i p.1)) (𝓝 p.1) := by
    have h := ((D.c i).symm.continuousAt ((D.c i).map_source hi)).tendsto
    rwa [(D.c i).left_inv hi] at h
  apply (hu.comp (f := v) _ hv).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hc.eventually eu),
    (D.c i).open_target.eventually_mem ((D.c i).map_source hi)] with z hz htz
  simpa only [Function.comp_apply,v,(D.c i).right_inv htz] using hz

section GroupOperations

variable [FiniteDimensional ℂ Z] [IsTopologicalGroup G]

theorem JointAt.mul (hg : ComplexSemisimple H e) (hf : JointAt D H b f p)
    (hg' : JointAt D H b g p) : JointAt D H b (fun q => f q * g q) p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.mul hg'.1,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := H.cover (f p)
  obtain ⟨l,hl⟩ := H.cover (g p)
  obtain ⟨F,hF,eF⟩ := hf.2 i j hi hj
  obtain ⟨G',hG,eG⟩ := hg'.2 i l hi hl
  let u := fun z : Z × Z => (H.c j).symm z.1 * (H.c l).symm z.2
  let a := (H.c j (f p),H.c l (g p))
  have hj' := (H.c j).map_source hj
  have hl' := (H.c l).map_source hl
  have he : u a ∈ (H.c k).source := by
    simpa only [u,a,(H.c j).left_inv hj,(H.c l).left_inv hl] using hk
  have hu : ContinuousAt u a :=
    (((H.c j).symm.continuousAt hj').comp (f := Prod.fst) (x := a) continuousAt_fst).mul
      (((H.c l).symm.continuousAt hl').comp (f := Prod.snd) (x := a) continuousAt_snd)
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) a := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [continuousAt_fst.eventually ((H.c j).open_target.eventually_mem hj'),
      continuousAt_snd.eventually ((H.c l).open_target.eventually_mem hl'),
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂ h₃
    exact hg.mult j l k y.1 y.2 h₁ h₂ h₃
  let v := fun z => (F z,G' z)
  have hval : a = v (D.c i p.1,b p.2) :=
    Prod.ext eF.self_of_nhds eG.self_of_nhds
  rw [hval] at hm
  refine ⟨(H.c k) ∘ u ∘ v,hm.comp (f := v) _ (hF.prodMk hG),?_⟩
  filter_upwards [eF,eG,hf.1.eventually ((H.c j).open_source.eventually_mem hj),
    hg'.1.eventually ((H.c l).open_source.eventually_mem hl)] with q eq₁ eq₂ h₁ h₂
  simp only [Function.comp_apply,v,u,← eq₁,← eq₂,(H.c j).left_inv h₁,(H.c l).left_inv h₂]

theorem JointAt.inv (hg : ComplexSemisimple H e) (hf : JointAt D H b f p) :
    JointAt D H b (fun q => (f q)⁻¹) p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.inv,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := H.cover (f p)
  obtain ⟨F,hF,eF⟩ := hf.2 i j hi hj
  have hj' := (H.c j).map_source hj
  let u := fun z : Z => ((H.c j).symm z)⁻¹
  have he : u (H.c j (f p)) ∈ (H.c k).source := by
    simpa only [u,(H.c j).left_inv hj] using hk
  have hu : ContinuousAt u (H.c j (f p)) := ((H.c j).symm.continuousAt hj').inv
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) (H.c j (f p)) := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [(H.c j).open_target.eventually_mem hj',
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂
    exact hg.inv j k y h₁ h₂
  rw [eF.self_of_nhds] at hm
  refine ⟨(H.c k) ∘ u ∘ F,hm.comp _ hF,?_⟩
  filter_upwards [eF,hf.1.eventually ((H.c j).open_source.eventually_mem hj)] with q eq h
  simp only [Function.comp_apply,u,← eq,(H.c j).left_inv h]

end GroupOperations

/-- A common neighborhood of the identity on which interpolation by
any smooth surface cutoff preserves jointly smooth group functions. -/
theorem interpolate_joint_properties (D : Charts S (Fin 2 → ℝ) κ)
    (hg : ComplexSemisimple H e) :
    ∃ V : Set G, IsOpen V ∧ (1:G) ∈ V ∧
      (∀ g ∈ V, interpolate H e g 0 = 1 ∧ interpolate H e g 1 = g) ∧
      (∀ t, interpolate H e 1 t = 1) ∧
      ∀ (f : S × T → G) (w : S → ℝ) (p : S × T), JointAt D H b f p →
        SmoothRealAt D w p.1 → f p ∈ V → w p.1 ∈ Icc 0 1 →
        JointAt D H b (fun q => interpolate H e (f q) (w q.1)) p := by
  obtain ⟨U,ho,h₀,hend,h1,hc,_⟩ := interpolate_properties D hg
  let C := H.c e
  have h₁ : (1:G) ∈ C.source := hg.identityChart
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (C.open_target.mem_nhds (C.map_source h₁))
  let V := C.source ∩ C ⁻¹' ball (C 1) r
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (C.open_source.mem_nhds hy.1)
      ((C.continuousAt hy.1).preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  refine ⟨U ∩ V,ho.inter hv,⟨h₀,h₁,mem_ball_self hr⟩,fun g h => hend g h.1,h1,?_⟩
  intro f w p hf hw hx htx
  have hw' : ContinuousAt (fun q : S × T => w q.1) p :=
    hw.1.comp (f := Prod.fst) continuousAt_fst
  refine ⟨(hc _ hx.1 _ htx).comp (f := fun q => (f q,w q.1)) (hf.1.prodMk_nhds hw'),?_⟩
  intro i j hi hj
  obtain ⟨F,hF,eF⟩ := hf.2 i e hi hx.2.1
  let a := (D.c i p.1,b p.2)
  let L := fun z : (Fin 2 → ℝ) × W =>
    C 1 + w ((D.c i).symm z.1) • (F z - C 1)
  have hL : ContDiffAt ℝ ∞ L a :=
    contDiffAt_const.add (((hw.2 i hi).comp (f := Prod.fst) a contDiffAt_fst).smul
      (hF.sub contDiffAt_const))
  have he : L a = C 1 + w p.1 • (C (f p) - C 1) := by
    simp only [L,a,(D.c i).left_inv hi,← eF.self_of_nhds,C]
  have hp : L a ∈ C.target := by
    rw [he]
    exact hr' ((convex_ball (C 1) r).add_smul_sub_mem (mem_ball_self hr) hx.2.2 htx)
  have hq : C.symm (L a) ∈ (H.c j).source := by
    rw [he]
    exact hj
  refine ⟨(H.c j) ∘ C.symm ∘ L,(H.change e j _ hp hq).comp a hL,?_⟩
  filter_upwards [eF,continuousAt_fst.eventually
    ((D.c i).open_source.eventually_mem hi)] with q eq h
  simp only [interpolate,Function.comp_apply,L,C,← eq,(D.c i).left_inv h]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
