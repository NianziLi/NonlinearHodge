import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000

variable {B S P E G κ η ι Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {A : Atlas P E S G ι} {H : Charts G Z η} {s : S}


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem into_projection (pr : Principal A D H) {i : ι} {f : X → E}
    (hf : ContDiffAt ℝ ∞ f x) (hi : f x ∈ (A.c i).target) :
    Into D (fun y => A.π ((A.c i).symm (f y))) x := by
  refine ⟨A.cπ.continuousAt.comp (((A.c i).symm.continuousAt hi).comp hf.continuousAt),?_⟩
  intro j hj
  exact (pr.projection i j (f x) hi hj).comp x hf

omit [Group G] in
theorem into_gauge (C : PrincipalPatch A D H s) {i : ι} {f : X → E}
    (hf : ContDiffAt ℝ ∞ f x) (hi : f x ∈ (A.c i).target)
    (hc : A.π ((A.c i).symm (f x)) ∈ C.V) :
    Into H (fun y => C.ρ ((A.c i).symm (f y))) x := by
  have cu : ContinuousAt C.ρ ((A.c i).symm (f x)) :=
    C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hc)
  refine ⟨cu.comp (f := (A.c i).symm ∘ f) (x := x) (((A.c i).symm.continuousAt hi).comp hf.continuousAt),?_⟩
  intro j hj
  exact (C.coSmooth i j (f x) hi hc hj).comp x hf

omit [Group G] in
theorem principal_product (C : PrincipalPatch A D H s) {i : ι} {a : X → S} {u : X → G}
    (ha : Into D a x) (hu : Into H u x) (hc : a x ∈ C.V)
    (hi : A.R (u x) (C.σ (a x)) ∈ (A.c i).source) :
    ContDiffAt ℝ ∞ (fun y => A.c i (A.R (u y) (C.σ (a y)))) x := by
  obtain ⟨k,hk⟩ := D.cover (a x)
  obtain ⟨j,hj⟩ := H.cover (u x)
  have sm := C.smooth k j i (D.c k (a x)) (H.c j (u x)) ((D.c k).map_source hk)
    ((H.c j).map_source hj)
    (by rw [(D.c k).left_inv hk]; exact hc)
    (by rw [(D.c k).left_inv hk,(H.c j).left_inv hj]; exact hi)
  apply (sm.comp (f := fun y => (D.c k (a y),H.c j (u y))) x
    ((ha.2 k hk).prodMk (hu.2 j hj))).congr_of_eventuallyEq
  filter_upwards [ha.1.eventually ((D.c k).open_source.eventually_mem hk),
    hu.1.eventually ((H.c j).open_source.eventually_mem hj)] with y h₁ h₂
  simp only [Function.comp_apply,(D.c k).left_inv h₁,(H.c j).left_inv h₂]

theorem curve_coordinate (L : Curve B D) {b : X → B} {a : X → S}
    (hb : ContDiffAt ℝ ∞ b x) (ha : Into D a x) (hl : (b x,a x) ∈ L.c.source) :
    ContDiffAt ℝ ∞ (fun y => (L.c (b y,a y)).2) x := by
  obtain ⟨k,hk⟩ := D.cover (a x)
  apply ((L.smooth (b x,a x) hl k hk).comp (f := fun y => (b y,D.c k (a y))) x
    (hb.prodMk (ha.2 k hk))).congr_of_eventuallyEq
  filter_upwards [ha.1.eventually ((D.c k).open_source.eventually_mem hk)] with y hy
  simp only [Function.comp_apply,(D.c k).left_inv hy]

theorem curve_inverse (L : Curve B D) {z : X → B × ℂ}
    (hz : ContDiffAt ℝ ∞ z x) (hl : z x ∈ L.c.target) :
    Into D (fun y => (L.c.symm (z y)).2) x := by
  obtain ⟨hc,hs⟩ := L.inverse _ hl
  exact ⟨hc.comp hz.continuousAt,fun i hi => (hs i hi).comp x hz⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
