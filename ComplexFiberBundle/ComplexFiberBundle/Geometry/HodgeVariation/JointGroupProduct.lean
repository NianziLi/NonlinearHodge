import ComplexFiberBundle.Geometry.HodgeVariation.JointGroupRegularity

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

/-- Joint smoothness of left multiplication on the full product
of the base, the parameter, and the group. -/
def JointActionAt (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η)
    (b : T → W) (f : S × T → G) (p : S × T) : Prop :=
  ∀ (g : G) i j k, p.1 ∈ (D.c i).source → g ∈ (H.c j).source →
    f p * g ∈ (H.c k).source →
    ∃ u : ((Fin 2 → ℝ) × W) × Z → Z, ContDiffAt ℝ ∞ u ((D.c i p.1,b p.2),H.c j g) ∧
      ∀ᶠ q in 𝓝 (p,g), H.c k (f q.1 * q.2) = u ((D.c i q.1.1,b q.1.2),H.c j q.2)

variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {b : T → W} {f : S × T → G} {p : S × T}
    [FiniteDimensional ℂ Z] [IsTopologicalGroup G]

theorem JointAt.action (hg : ComplexSemisimple H e) (hf : JointAt D H b f p) :
    JointActionAt D H b f p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  intro g i j k hi hj hk
  obtain ⟨l,hl⟩ := H.cover (f p)
  obtain ⟨F,hF,eF⟩ := hf.2 i l hi hl
  let u := fun z : Z × Z => (H.c l).symm z.1 * (H.c j).symm z.2
  let a := (H.c l (f p),H.c j g)
  have hl' := (H.c l).map_source hl
  have hj' := (H.c j).map_source hj
  have he : u a ∈ (H.c k).source := by
    simpa only [u,a,(H.c l).left_inv hl,(H.c j).left_inv hj] using hk
  have hu : ContinuousAt u a :=
    (((H.c l).symm.continuousAt hl').comp (f := Prod.fst) (x := a) continuousAt_fst).mul
      (((H.c j).symm.continuousAt hj').comp (f := Prod.snd) (x := a) continuousAt_snd)
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) a := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [continuousAt_fst.eventually ((H.c l).open_target.eventually_mem hl'),
      continuousAt_snd.eventually ((H.c j).open_target.eventually_mem hj'),
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂ h₃
    exact hg.mult l j k y.1 y.2 h₁ h₂ h₃
  let v := fun z : ((Fin 2 → ℝ) × W) × Z => (F z.1,z.2)
  let x := ((D.c i p.1,b p.2),H.c j g)
  have hv : ContDiffAt ℝ ∞ v x :=
    (hF.comp (f := Prod.fst) x contDiffAt_fst).prodMk contDiffAt_snd
  have hval : a = v x := Prod.ext eF.self_of_nhds rfl
  rw [hval] at hm
  refine ⟨(H.c k) ∘ u ∘ v,hm.comp (f := v) x hv,?_⟩
  filter_upwards [continuousAt_fst.eventually eF,continuousAt_fst.eventually
    (hf.1.eventually ((H.c l).open_source.eventually_mem hl)),
    continuousAt_snd.eventually ((H.c j).open_source.eventually_mem hj)] with q eq h₁ h₂
  simp only [Function.comp_apply,v,u,← eq,(H.c l).left_inv h₁,(H.c j).left_inv h₂]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
