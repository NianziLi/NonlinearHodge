import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace FrameAtlas
variable {E' α : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A second collection of real charts for the same smooth total space. -/
structure Compatible (A : Atlas P E S G ι)
    (C : α → OpenPartialHomeomorph P E') : Prop where
  forward : ∀ a i p, p ∈ (A.c i).source → p ∈ (C a).source →
    ContDiffAt ℝ ∞ ((C a) ∘ (A.c i).symm) (A.c i p)
  inverse : ∀ a i p, p ∈ (A.c i).source → p ∈ (C a).source →
    ContDiffAt ℝ ∞ ((A.c i) ∘ (C a).symm) (C a p)

variable {C : α → OpenPartialHomeomorph P E'} (h : Compatible A C)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
include h in
theorem chart_change (a b : α) {x : E'} (hx : x ∈ (C a).target)
    (hp : (C a).symm x ∈ (C b).source) :
    ContDiffAt ℝ ∞ ((C b) ∘ (C a).symm) x := by
  let p := (C a).symm x
  obtain ⟨i,hi⟩ := A.cover p
  have ha := h.inverse a i p hi ((C a).map_target hx)
  have hb := h.forward b i p hi hp
  rw [show C a p = x from (C a).right_inv hx] at ha
  apply (hb.comp (f := (A.c i) ∘ (C a).symm) x ha).congr_of_eventuallyEq
  filter_upwards [((C a).symm.continuousAt hx).eventually
    ((A.c i).open_source.eventually_mem hi)] with y hy
  simp only [Function.comp_apply,(A.c i).left_inv hy]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
include h in
theorem back (a : α) (i : ι) {x : E'} (hx : x ∈ (C a).target)
    (hi : (C a).symm x ∈ (A.c i).source) :
    ContDiffAt ℝ ∞ ((A.c i) ∘ (C a).symm) x := by
  have ha := h.inverse a i _ hi ((C a).map_target hx)
  rwa [(C a).right_inv hx] at ha

variable {B : Atlas P E' S G α} (hs : Compatible A B.c) (pr : Principal A D H)
    (hπ : B.π = A.π) (hR : B.R = A.R)

omit [IsTopologicalGroup G] in
include hs pr hπ hR in
theorem principal : Principal B D H := by
  refine ⟨by rw [hR]; exact pr.joint,by rw [hR]; exact pr.unit,
    by rw [hR]; exact pr.act,by rw [hR]; exact pr.free,?_,?_⟩
  · intro a k x hx hd
    rw [hπ] at hd ⊢
    obtain ⟨i,hi⟩ := A.cover ((B.c a).symm x)
    have hf := back hs a i hx hi
    have hp := pr.projection i k _ ((A.c i).map_source hi) (by rwa [(A.c i).left_inv hi])
    apply (hp.comp (f := (A.c i) ∘ (B.c a).symm) x hf).congr_of_eventuallyEq
    filter_upwards [((B.c a).symm.continuousAt hx).eventually
      ((A.c i).open_source.eventually_mem hi)] with y hy
    simp only [Function.comp_apply,(A.c i).left_inv hy]
  · intro x
    obtain ⟨C⟩ := pr.patches x
    refine ⟨⟨C.V,C.op,C.mem,C.σ,C.ρ,by rw [hπ]; exact C.projects,
      by rw [hπ,hR]; exact C.trivial,by rw [hR]; exact C.inverse,C.cont,
      by rw [hπ]; exact C.contGroup,?_,?_⟩⟩
    · intro l j a y z hy hz hm ha
      rw [hR] at ha ⊢
      let f := fun q : (Fin 2 → ℝ) × Z =>
        A.R ((H.c j).symm q.2) (C.σ ((D.c l).symm q.1))
      obtain ⟨i,hi⟩ := A.cover (f (y,z))
      have hd := C.smooth l j i y z hy hz hm hi
      have hg := hs.forward a i _ hi ha
      have hc : ContinuousAt f (y,z) := by
        have hu : ContinuousAt (fun q : (Fin 2 → ℝ) × Z => C.σ ((D.c l).symm q.1)) (y,z) :=
          (C.cont.continuousAt (C.op.mem_nhds hm)).comp
            (f := fun q : (Fin 2 → ℝ) × Z => (D.c l).symm q.1) (x := (y,z))
            (((D.c l).symm.continuousAt hy).comp (f := Prod.fst) (x := (y,z)) continuousAt_fst)
        have hv : ContinuousAt (fun q : (Fin 2 → ℝ) × Z => (H.c j).symm q.2) (y,z) :=
          ((H.c j).symm.continuousAt hz).comp (f := Prod.snd) (x := (y,z)) continuousAt_snd
        exact pr.joint.continuousAt.comp (f := fun q : (Fin 2 → ℝ) × Z =>
          ((H.c j).symm q.2,C.σ ((D.c l).symm q.1))) (hv.prodMk_nhds hu)
      apply (hg.comp (f := (A.c i) ∘ f) (y,z) hd).congr_of_eventuallyEq
      filter_upwards [hc.eventually ((A.c i).open_source.eventually_mem hi)] with w hw
      exact congrArg (B.c a) ((A.c i).left_inv hw).symm
    · intro a j y hy hm hg
      rw [hπ] at hm
      obtain ⟨i,hi⟩ := A.cover ((B.c a).symm y)
      have hf := back hs a i hy hi
      have hp := C.coSmooth i j _ ((A.c i).map_source hi)
        (by rwa [(A.c i).left_inv hi]) (by rwa [(A.c i).left_inv hi])
      apply (hp.comp (f := (A.c i) ∘ (B.c a).symm) y hf).congr_of_eventuallyEq
      filter_upwards [((B.c a).symm.continuousAt hy).eventually
        ((A.c i).open_source.eventually_mem hi)] with w hw
      simp only [Function.comp_apply,(A.c i).left_inv hw]

end FrameAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
