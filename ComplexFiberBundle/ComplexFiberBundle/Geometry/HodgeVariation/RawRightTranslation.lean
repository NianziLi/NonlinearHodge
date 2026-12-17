import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsPatch

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw

variable {P S G ι η B F E Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The group action written in local holomorphic coordinates on both
the total space and the group. -/
def JointAction (A : Atlas P E S G ι) (H : Charts G Z η) (C D : Patch B F E Z)
    (i j : ι) (k : η) (p : B × E) (g : G) : Prop :=
  DifferentiableAt ℂ (fun q : (B × F) × Z =>
    let y := C.c.symm q.1
    D.c (y.1,A.c j (A.R ((H.c k).symm q.2) ((A.c i).symm y.2)))) (C.c p,H.c k g)

/-- Fixing the group argument and using the right-translated real chart
reduces the local action to the change of holomorphic coordinates. -/
theorem holomorphic_translate {A : Atlas P E S G ι} {H : Charts G Z η}
    {C D : Patch B F E Z} {i : ι} {k : η} {p : B × E} {g : G}
    (hx : p.2 ∈ (A.c i).target) (hc : p ∈ C.c.source) (hg : g ∈ (H.c k).source)
    (ha : JointAction A H C D i (A.tr i g) k p g) :
    DifferentiableAt ℂ (D.c ∘ C.c.symm) (C.c p) := by
  have hd : DifferentiableAt ℂ (fun z : B × F => (z,H.c k g)) (C.c p) := by fun_prop
  have hs : ContinuousAt (fun z => (C.c.symm z).2) (C.c p) :=
    (C.c.symm.continuousAt (C.c.map_source hc)).snd
  have ht : (C.c.symm (C.c p)).2 ∈ (A.c i).target := by rwa [C.c.left_inv hc]
  unfold JointAction at ha
  apply (ha.comp (f := fun z : B × F => (z,H.c k g)) (C.c p) hd).congr_of_eventuallyEq
  filter_upwards [hs.eventually ((A.c i).open_target.eventually_mem ht)] with z hz
  have hz' : (C.c.symm z).2 ∈ (A.c (A.tr i g)).target := by rwa [A.tr_target]
  dsimp only [Function.comp_apply]
  rw [(H.c k).left_inv hg,← A.tr_inv i g _ hz,(A.c (A.tr i g)).right_inv hz']

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
