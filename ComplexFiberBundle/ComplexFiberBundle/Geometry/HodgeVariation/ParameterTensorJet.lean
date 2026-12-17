import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S E G ν : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set B} {b : B} {i : ν} {x : E} {A : Atlas Q E S G ν}
    {K : ν → B × E → B →L[ℝ] E} {R : ν → B × E → E →L[ℝ] E}
    {θ : ν → B × E → E →L[ℝ] Z}


def variation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : B × E → Y) (b v : B) (x : E) := fderiv ℝ f (b,x) (v,0)

theorem along_parameter {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : B × E → Y} (hf : DifferentiableAt ℝ f (b,x)) (v : B) :
    HasDerivAt (fun t => f (line b v t,x)) (variation f b v x) 0 := by
  have hh := hf.hasFDerivAt
  rw [← line_zero b v] at hh
  have he := hh.comp_hasDerivAt 0 ((along b v).prodMk (hasDerivAt_const (0 : ℝ) x))
  rw [line_zero] at he
  exact he

theorem variation_diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : B × E → Y} (hf : ContDiffAt ℝ ∞ f (b,x)) (v : B) :
    ContDiffAt ℝ ∞ (variation f b v) x ∧
      ∀ u, fderiv ℝ (variation f b v) x u = fderiv ℝ (fderiv ℝ f) (b,x) (v,0) (0,u) := by
  have di : ContDiffAt ℝ ∞ (fun y : E => (b,y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨((hf.fderiv_right (m := ∞) (by simp)).comp x di).clm_apply contDiffAt_const,?_⟩
  intro u
  have hd := ((d2 hf).hasFDerivAt.comp (f := fun y : E => (b,y)) x
    ((hasFDerivAt_const b x).prodMk (hasFDerivAt_id x))).clm_apply (hasFDerivAt_const (v,(0 : E)) x)
  have he := DFunLike.congr_fun hd.fderiv u
  rw [symD hf]
  change fderiv ℝ (variation f b v) x u =
    fderiv ℝ f (b,x) 0 + fderiv ℝ (fderiv ℝ f) (b,x) (0,u) (v,0) at he
  rwa [map_zero,zero_add] at he

theorem laws (h : HolomorphicPair A F U K R θ) (hb : b ∈ U)
    (hx : x ∈ (A.c i).target) (u : E) :
    R i (b,x) (R i (b,x) u) = -u ∧ θ i (b,x) (R i (b,x) u) = Complex.I • θ i (b,x) u := by
  obtain ⟨C,_⟩ := h.coordinates b hb i x hx
  constructor
  · have ht := congrArg Prod.snd (C.square (0,u))
    simp only [total,smul_zero,map_zero,zero_add] at ht
    exact ht
  · rw [C.relativeForm _ C.mem,C.relativeForm _ C.mem]
    have he := congrArg Prod.snd (C.complexStructure _ C.mem (0,u))
    simp only [total,smul_zero,map_zero,zero_add,Prod.smul_snd] at he
    rw [he,map_smul]

theorem linearized_type (h : HolomorphicPair A F U K R θ) (hb : b ∈ U)
    (hx : x ∈ (A.c i).target) (v : B) (u : E) :
    variation (R i) b v x (R i (b,x) u) = -R i (b,x) (variation (R i) b v x u) ∧
    variation (θ i) b v x (R i (b,x) u) + θ i (b,x) (variation (R i) b v x u) =
      Complex.I • variation (θ i) b v x u := by
  have sm := h.smooth b hb i x hx
  have d := along_parameter (sm.2.1.differentiableAt (by simp)) v
  have e := along_parameter (sm.2.2.differentiableAt (by simp)) v
  have a := d.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have c := e.clm_apply (hasDerivAt_const (0 : ℝ) u)
  simp only [map_zero,add_zero] at a c
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), line b v t ∈ U := by
    apply (along b v).continuousAt.eventually
    rw [line_zero]
    exact h.op.eventually_mem hb
  have hJ := (d.clm_apply a).unique ((hasDerivAt_const (0 : ℝ) (-u)).congr_of_eventuallyEq
    (hh.mono fun _ ht => (laws h ht hx u).1))
  have hp := (e.clm_apply a).unique ((c.const_smul Complex.I).congr_of_eventuallyEq
    (hh.mono fun _ ht => (laws h ht hx u).2))
  simp only [line_zero] at hJ hp
  exact ⟨eq_neg_of_add_eq_zero_left hJ,hp⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
