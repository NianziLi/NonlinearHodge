import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicLastVariable

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


def RealGroupAt (H : Charts G Z η) (g : E → G) (x : E) : Prop :=
  ContinuousAt g x ∧ ∀ k, g x ∈ (H.c k).source → DifferentiableAt ℝ (H.c k ∘ g) x

namespace RealGroupAt
variable {f g : E → G} {x : E}

omit [IsTopologicalGroup G] [Group G] in
theorem congr (hf : RealGroupAt H f x) (he : g =ᶠ[𝓝 x] f) : RealGroupAt H g x := by
  refine ⟨hf.1.congr_of_eventuallyEq he,?_⟩
  intro k hk
  rw [he.self_of_nhds] at hk
  exact (hf.2 k hk).congr_of_eventuallyEq (he.fun_comp _)

theorem mul (hf : RealGroupAt H f x) (hg : RealGroupAt H g x) (hc : ComplexSemisimple H e) :
    RealGroupAt H (fun y => f y * g y) x := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  obtain ⟨j,hj⟩ := H.cover (g x)
  have hd := hc.mult i j k _ _ ((H.c i).map_source hi) ((H.c j).map_source hj) (by
    rw [(H.c i).left_inv hi,(H.c j).left_inv hj]; exact hk)
  apply ((hd.restrictScalars ℝ).comp x ((hf.2 i hi).prodMk (hg.2 j hj))).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.mem_nhds hi),
    hg.1.eventually ((H.c j).open_source.mem_nhds hj)] with y hy hy'
  simp only [Function.comp_apply,(H.c i).left_inv hy,(H.c j).left_inv hy']

theorem inv (hf : RealGroupAt H f x) (hc : ComplexSemisimple H e) :
    RealGroupAt H (fun y => (f y)⁻¹) x := by
  refine ⟨hf.1.inv,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  have hd := hc.inv i k _ ((H.c i).map_source hi) (by
    rw [(H.c i).left_inv hi]; exact hk)
  apply ((hd.restrictScalars ℝ).comp x (hf.2 i hi)).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.mem_nhds hi)] with y hy
  simp only [Function.comp_apply,(H.c i).left_inv hy]



end RealGroupAt

namespace PrincipalPatch
variable {a : X} (C : PrincipalPatch A D H a)

omit [IsTopologicalGroup G] [Group G] in
theorem read_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : V → P} {z : V} {i : ι} (hm : A.π (s z) ∈ C.V)
    (hi : s z ∈ (A.c i).source) (hc : ContinuousAt s z)
    (hs : DifferentiableAt ℝ (A.c i ∘ s) z) :
    RealGroupAt H (C.ρ ∘ s) z := by
  refine ⟨(C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hm)).comp hc,?_⟩
  intro k hk
  have hd := C.coSmooth i k _ ((A.c i).map_source hi) (by rw [(A.c i).left_inv hi]; exact hm)
    (by rw [(A.c i).left_inv hi]; exact hk)
  apply ((hd.differentiableAt (by simp)).comp z hs).congr_of_eventuallyEq
  filter_upwards [hc ((A.c i).open_source.mem_nhds hi)] with w hw
  simp only [Function.comp_apply,(A.c i).left_inv hw]

omit [IsTopologicalGroup G] in
theorem read_action (pr : Principal A D H) (p : P) (hp : A.π p ∈ C.V) (a : G) :
    C.ρ (A.R a p) = C.ρ p * a := by
  rw [← C.inverse _ hp (C.ρ p * a),← pr.act,C.trivial p hp]

end PrincipalPatch

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
