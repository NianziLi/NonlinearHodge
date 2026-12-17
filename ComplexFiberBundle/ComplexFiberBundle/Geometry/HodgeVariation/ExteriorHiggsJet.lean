import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.ParameterTensorJet

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet

variable {B E Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The fiberwise exterior derivative of the relative form, evaluated
on two constant tangent vectors in real product coordinates. -/
def exterior (Φ : B × E → E →L[ℝ] Z) (b : B) (x w u : E) : Z :=
  fderiv ℝ Φ (b,x) (0,w) u - fderiv ℝ Φ (b,x) (0,u) w

variable {P S G ι F : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set B} {K : ι → B × E → B →L[ℝ] E}
    {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}

/-- In adapted coordinates the second derivatives of the chart cancel
by symmetry. The remaining alternating derivative is complex linear. -/
theorem exterior_type {A : Atlas P E S G ι} (h : HolomorphicPair A F U K J Φ)
    {b : B} (hb : b ∈ U) {i : ι} {x : E} (hx : x ∈ (A.c i).target) (w u : E) :
    exterior (Φ i) b x (J i (b,x) w) u = Complex.I • exterior (Φ i) b x w u := by
  obtain ⟨C,_⟩ := h.coordinates b hb i x hx
  have ha := C.toAdapted 0
  have hp := (h.smooth b hb i x hx).2.2.differentiableAt (by simp)
  have he (r s : E) : exterior (Φ i) b x r s =
      fderiv ℂ C.a (b,C.z (b,x)) (0,slope C.z (b,x) r) (slope C.z (b,x) s) -
      fderiv ℂ C.a (b,C.z (b,x)) (0,slope C.z (b,x) s) (slope C.z (b,x) r) := by
    have eq : ds C.z (b,x) (0,r) s = ds C.z (b,x) (0,s) r :=
      symD ha.1 (0,r) (0,s)
    rw [exterior,verticalPhi ha hp,verticalPhi ha hp,eq]
    exact add_sub_add_right_eq_sub _ _ _
  have hw := (ha.2.2.2.2.self_of_nhds w).1
  have hl : ((0 : B),slope C.z (b,x) (J i (b,x) w)) =
      Complex.I • ((0 : B),slope C.z (b,x) w) :=
    Prod.ext (smul_zero Complex.I).symm hw
  rw [he,he,hl,map_smul,smul_apply,hw,map_smul,smul_sub]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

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


/-- Differentiate the (2,0)-condition for the exterior derivative
against one real vector twice. This eliminates the right-hand side
identically, before choosing a frame. -/
theorem linearized_exterior (h : HolomorphicPair A F U K R θ)
    (hb : b ∈ U) (hx : x ∈ (A.c i).target) (v : B) (u : E) :
    let κ := variation (θ i) b v
    let a := variation (R i) b v x
    fderiv ℝ κ x (R i (b,x) u) u - fderiv ℝ κ x u (R i (b,x) u) +
      exterior (θ i) b x (a u) u = 0 := by
  intro κ a
  have sm := h.smooth b hb i x hx
  have d := along_parameter (sm.2.1.differentiableAt (by simp)) v
  have e := along_parameter (d2 sm.2.2) v
  have J := d.clm_apply (hasDerivAt_const (0 : ℝ) u)
  simp only [map_zero,add_zero] at J
  have g := (hasDerivAt_const (0 : ℝ) (0 : B)).prodMk J
  have α := (e.clm_apply g).clm_apply (hasDerivAt_const (0 : ℝ) u)
  have β := (e.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : B),u))).clm_apply J
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), line b v t ∈ U := by
    apply (along b v).continuousAt.eventually
    rw [line_zero]
    exact h.op.eventually_mem hb
  have hz := (α.sub β).unique ((hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq (by
    filter_upwards [hh] with t ht
    have he := exterior_type h ht hx u u
    simp only [exterior,sub_self,smul_zero] at he
    exact he))
  simp only [line_zero,map_zero,add_zero,add_apply,variation] at hz
  have he := (variation_diff sm.2.2 v).2
  change ∀ w, fderiv ℝ κ x w = _ at he
  rw [he,he]
  unfold exterior
  dsimp only [a,variation]
  rw [← hz]
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
