import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B S G κ η Z X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}

/-- A smooth coordinate function whose value lies in the chart target
yields a smooth group-valued map in every chart at that point. -/
theorem into_inverse {j : η} {z : X → Z} (hz : ContDiffAt ℝ ∞ z x)
    (hj : z x ∈ (H.c j).target) : Into H (fun y => (H.c j).symm (z y)) x := by
  refine ⟨((H.c j).symm.continuousAt hj).comp hz.continuousAt,?_⟩
  intro k hk
  exact (H.change j k _ hj hk).comp x hz

/-- Evaluate a jointly smooth gauge along a smooth base point and parameter. -/
theorem into_joint {a : X → S} {b : X → B} {u : S × B → G}
    (ha : Into D a x) (hb : ContDiffAt ℝ ∞ b x)
    (hu : JointAt D H id u (a x,b x)) : Into H (fun y => u (a y,b y)) x := by
  have h := ha.1.prodMk hb.continuousAt
  refine ⟨hu.1.comp (f := fun y => (a y,b y)) h,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := D.cover (a x)
  obtain ⟨v,hv,he⟩ := hu.2 i j hi hj
  have hs := (ha.2 i hi).prodMk hb
  apply (hv.comp (f := fun y => (D.c i (a y),b y)) x hs).congr_of_eventuallyEq
  exact h.eventually he

variable [Group G] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {f g : X → G} {e : η}

theorem Into.mul (hg : ComplexSemisimple H e) (hf : Into H f x)
    (hg' : Into H g x) : Into H (fun y => f y * g y) x := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.mul hg'.1,?_⟩
  intro k hk
  obtain ⟨j,hj⟩ := H.cover (f x)
  obtain ⟨l,hl⟩ := H.cover (g x)
  let u := fun p : Z × Z => (H.c j).symm p.1 * (H.c l).symm p.2
  let a := (H.c j (f x),H.c l (g x))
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
  apply (hm.comp (f := fun y => (H.c j (f y),H.c l (g y))) x
    ((hf.2 j hj).prodMk (hg'.2 l hl))).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c j).open_source.eventually_mem hj),
    hg'.1.eventually ((H.c l).open_source.eventually_mem hl)] with y h₁ h₂
  simp only [Function.comp_apply,u,(H.c j).left_inv h₁,(H.c l).left_inv h₂]

theorem Into.inv (hg : ComplexSemisimple H e) (hf : Into H f x) :
    Into H (fun y => (f y)⁻¹) x := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.inv,?_⟩
  intro k hk
  obtain ⟨j,hj⟩ := H.cover (f x)
  have hj' := (H.c j).map_source hj
  let u := fun p : Z => ((H.c j).symm p)⁻¹
  have he : u (H.c j (f x)) ∈ (H.c k).source := by
    simpa only [u,(H.c j).left_inv hj] using hk
  have hu : ContinuousAt u (H.c j (f x)) := ((H.c j).symm.continuousAt hj').inv
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) (H.c j (f x)) := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [(H.c j).open_target.eventually_mem hj',
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂
    exact hg.inv j k y h₁ h₂
  apply (hm.comp (f := (H.c j) ∘ f) x (hf.2 j hj)).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c j).open_source.eventually_mem hj)] with y hy
  simp only [Function.comp_apply,u,(H.c j).left_inv hy]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
