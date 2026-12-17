import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S B κ α : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {T : Parameter}
    {N : ComplexBase B} {c : B → α → OpenPartialHomeomorph S ℂ} {p : T.Pts → B}


variable (hT : IsOpen T.region) (h : MarkedCoordinates N D c) (hp : N.plots T p)

namespace MarkedCoordinates
variable (t₀ : T.Pts) (i : α)
include hp hT h in
theorem pulled_forward {t : Coord T.dim} {x : S} (ht : t ∈ T.region)
    (hx : x ∈ (c (p (ret t₀ t)) i).source) (j : κ) (hj : x ∈ (D.c j).source) :
    ContDiffAt ℝ ∞ (fun q : Coord T.dim × (Fin 2 → ℝ) =>
      c (p (ret t₀ q.1)) i ((D.c j).symm q.2)) (t,D.c j x) := by
  let u := ret t₀ t
  let b := p u
  have hv : u.val = t := val_ret t₀ ht
  let a := fun q : Coord T.dim × (Fin 2 → ℝ) =>
    (N.c b (p (ret t₀ q.1)),q.2)
  have ha : ContDiffAt ℝ ∞ a (t,D.c j x) := by
    have hk := base_smooth hT hp t₀ u
    rw [hv] at hk
    exact (hk.comp (f := Prod.fst) (t,D.c j x) contDiffAt_fst).prodMk contDiffAt_snd
  have hg := (h.smooth b i j x hx hj).comp (f := a) (t,D.c j x) ha
  apply hg.congr_of_eventuallyEq
  have he := base_inverse_near hT hp t₀ u
  rw [hv] at he
  have hf : ContinuousAt Prod.fst (t,D.c j x) := continuousAt_fst
  filter_upwards [hf.eventually he] with q hq
  exact congrArg (fun v => c v i ((D.c j).symm q.2)) hq.symm

include hp hT h in
theorem pulled_inverse {t : Coord T.dim} {z : ℂ} (ht : t ∈ T.region)
    (hz : z ∈ (c (p (ret t₀ t)) i).target) :
    Into D (fun q : Coord T.dim × ℂ => (c (p (ret t₀ q.1)) i).symm q.2) (t,z) := by
  let u := ret t₀ t
  let b := p u
  have hv : u.val = t := val_ret t₀ ht
  let a := fun q : Coord T.dim × ℂ => (N.c b (p (ret t₀ q.1)),q.2)
  let g := fun q : Coord (N.dim b) × ℂ => (c ((N.c b).symm q.1) i).symm q.2
  let f := fun q : Coord T.dim × ℂ => (c (p (ret t₀ q.1)) i).symm q.2
  have ha : ContDiffAt ℝ ∞ a (t,z) := by
    have hk := base_smooth hT hp t₀ u
    rw [hv] at hk
    exact (hk.comp (f := Prod.fst) (t,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hg : Into D g (a (t,z)) := h.inverse b i z hz
  have he : f =ᶠ[𝓝 (t,z)] g ∘ a := by
    have hd := base_inverse_near hT hp t₀ u
    rw [hv] at hd
    have hf : ContinuousAt Prod.fst (t,z) := continuousAt_fst
    filter_upwards [hf.eventually hd] with q hq
    exact congrArg (fun v => (c v i).symm q.2) hq.symm
  refine ⟨(hg.1.comp (f := a) ha.continuousAt).congr he.symm,?_⟩
  intro j hj
  have hj' : g (a (t,z)) ∈ (D.c j).source := by
    change (g ∘ a) (t,z) ∈ (D.c j).source
    rw [← he.self_of_nhds]
    exact hj
  exact ((hg.2 j hj').comp (f := a) (t,z) ha).congr_of_eventuallyEq (he.fun_comp (D.c j))

def chart (hT : IsOpen T.region) (h : MarkedCoordinates N D c) (hp : N.plots T p)
    (t₀ : T.Pts) (i : α) : OpenPartialHomeomorph (Coord T.dim × S) (Coord T.dim × ℂ) where
  toFun q := (q.1,c (p (ret t₀ q.1)) i q.2)
  invFun q := (q.1,(c (p (ret t₀ q.1)) i).symm q.2)
  source := {q | q.1 ∈ T.region ∧ q.2 ∈ (c (p (ret t₀ q.1)) i).source}
  target := {q | q.1 ∈ T.region ∧ q.2 ∈ (c (p (ret t₀ q.1)) i).target}
  map_source' q hq := ⟨hq.1,(c _ i).map_source hq.2⟩
  map_target' q hq := ⟨hq.1,(c _ i).map_target hq.2⟩
  left_inv' q hq := Prod.ext rfl ((c _ i).left_inv hq.2)
  right_inv' q hq := Prod.ext rfl ((c _ i).right_inv hq.2)
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hf : ContinuousAt (fun y : Coord T.dim × S => (p (ret t₀ y.1),y.2)) q :=
      (hp.1.continuousAt.comp ((ret_cont hT t₀ hq.1).comp continuousAt_fst)).prodMk
        continuousAt_snd
    exact inter_mem (continuousAt_fst.preimage_mem_nhds (hT.mem_nhds hq.1))
      (hf.preimage_mem_nhds ((h.op i).mem_nhds hq.2))
  open_target := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hf : ContinuousAt (fun y : Coord T.dim × ℂ => (p (ret t₀ y.1),y.2)) q :=
      (hp.1.continuousAt.comp ((ret_cont hT t₀ hq.1).comp continuousAt_fst)).prodMk
        continuousAt_snd
    exact inter_mem (continuousAt_fst.preimage_mem_nhds (hT.mem_nhds hq.1))
      (hf.preimage_mem_nhds ((h.hol.2.1 i).mem_nhds hq.2))
  continuousOn_toFun q hq := by
    let a := fun y : Coord T.dim × S => (p (ret t₀ y.1),y.2)
    have hf : ContinuousAt a q :=
      (hp.1.continuousAt.comp ((ret_cont hT t₀ hq.1).comp continuousAt_fst)).prodMk
        continuousAt_snd
    exact (continuousAt_fst.prodMk ((h.cont i (a q) hq.2).comp (f := a) hf)).continuousWithinAt
  continuousOn_invFun q hq :=
    (continuousAt_fst.prodMk (pulled_inverse hT h hp t₀ i hq.1 hq.2).1).continuousWithinAt

def pulled (hT : IsOpen T.region) (h : MarkedCoordinates N D c) (hp : N.plots T p)
    (t₀ : T.Pts) (i : α) : Curve (Coord T.dim) D where
  c := chart hT h hp t₀ i
  first _ _ := rfl
  smooth _ hq := pulled_forward hT h hp t₀ i hq.1 hq.2
  inverse _ hq := pulled_inverse hT h hp t₀ i hq.1 hq.2

theorem realizes : Realizes (T := T) (pulled hT h hp t₀) (fun t => c (p t)) := by
  intro k t x hx
  have ht : x ∈ (c (p (ret t₀ t.val)) k).source := by rwa [ret_val]
  refine ⟨⟨t.property,ht⟩,Prod.ext rfl ?_⟩
  change c (p (ret t₀ t.val)) k x = _
  rw [ret_val]

end MarkedCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
