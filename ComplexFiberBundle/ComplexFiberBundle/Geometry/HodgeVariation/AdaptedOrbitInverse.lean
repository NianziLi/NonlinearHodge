import ComplexFiberBundle.Geometry.HodgeVariation.ReductionGroupCoordinate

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

namespace AdaptedChart

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {K : ι → B × E → B →L[ℝ] E} {I : ι → B × E → E →L[ℝ] E}
  {Φ : ι → B × E → E →L[ℝ] Z} {i l : ι}


open NonlinearHodge.PaperGeometry.LocalDolbeault

theorem section_holomorphic {s : ℂ → E} {z : ℂ}
    (C : AdaptedChart F K I Φ i (0,s z))
    (hs : DifferentiableAt ℝ s z)
    (he : ∀ v, fderiv ℝ s z (Complex.I * v) = I i (0,s z) (fderiv ℝ s z v)) :
    DifferentiableAt ℂ (fun w => C.chart (0,s w)) z := by
  let u := fun w => ((0:B),s w)
  have hc := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds C.mem)).differentiableAt (by simp)
  have hd : HasFDerivAt u ((0 : ℂ →L[ℝ] B).prod (fderiv ℝ s z)) z :=
    (hasFDerivAt_const _ _).prodMk hs.hasFDerivAt
  have ht := hc.hasFDerivAt.comp z hd
  apply NonlinearHodge.PaperGeometry.LocalDolbeault.differentiableAt_of_dbar_eq_zero ht.differentiableAt
  ext1 v
  rw [dbar,ht.fderiv,antiPart_apply]
  let T := fderiv ℝ C.chart (0,s z)
  have h : T (0,fderiv ℝ s z (Complex.I * v)) = Complex.I • T (0,fderiv ℝ s z v) := by
    simpa only [total,smul_zero,map_zero,zero_add,he] using
      C.complexStructure _ C.mem (0,fderiv ℝ s z v)
  change (2:ℂ)⁻¹ • (T (0,fderiv ℝ s z v) + Complex.I • T (0,fderiv ℝ s z (Complex.I * v))) = 0
  rw [h,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

variable {p : P} {a : G} {k : η}
  (C : AdaptedChart F K I Φ i (0,A.c i p))
  (C' : AdaptedChart F K I Φ l (0,A.c l (A.R a p)))

def actAt (H : Charts G Z η) (k : η) (q : (B × F) × Z) :=
  let y := C.chart.symm q.1
  C'.chart (y.1,A.c l (A.R ((H.c k).symm q.2) ((A.c i).symm y.2)))

omit [IsTopologicalGroup G] [Group G] in
theorem actAt_eq (hi : p ∈ (A.c i).source) (w : Z) :
    C.actAt C' H k (C.chart (0,A.c i p),w) =
      C'.chart (0,A.c l (A.R ((H.c k).symm w) p)) := by
  simp only [actAt,C.chart.left_inv C.mem,(A.c i).left_inv hi]

def readAt (H : Charts G Z η) {x : X} (T : PrincipalPatch A D H x) (k : η)
    (v : B × F) := H.c k ((T.ρ p)⁻¹ * T.ρ ((A.c l).symm (C'.chart.symm v).2))

theorem readAt_diff (pr : Principal A D H) (hg : ComplexSemisimple H e)
    {x : X} (T : PrincipalPatch A D H x) (hx : A.π p ∈ T.V)
    (hl : A.R a p ∈ (A.c l).source) (hk : a ∈ (H.c k).source) :
    DifferentiableAt ℝ (C'.readAt H T k) (C'.chart (0,A.c l (A.R a p))) := by
  let v := C'.chart (0,A.c l (A.R a p))
  let y := fun w => (C'.chart.symm w).2
  let t := (A.c l).symm ∘ y
  have hy : DifferentiableAt ℝ y v :=
    ((C'.inverseSmooth.contDiffAt (C'.chart.open_target.mem_nhds
      (C'.chart.map_source C'.mem))).differentiableAt (by simp)).snd
  have ey : y v = A.c l (A.R a p) := congrArg Prod.snd (C'.chart.left_inv C'.mem)
  have et : t v = A.R a p := by rw [show t v = (A.c l).symm (y v) from rfl,ey,(A.c l).left_inv hl]
  have hm : y v ∈ (A.c l).target := by rw [ey]; exact (A.c l).map_source hl
  have ht : ContinuousAt t v := ((A.c l).continuousAt_symm hm).comp hy.continuousAt
  have hT : A.π (t v) ∈ T.V := by
    rw [et,← (A.fibers p (A.R a p)).mpr ⟨a,rfl⟩]
    exact hx
  have hdt : DifferentiableAt ℝ (A.c l ∘ t) v := by
    apply hy.congr_of_eventuallyEq
    filter_upwards [hy.continuousAt ((A.c l).open_target.mem_nhds hm)] with w hw
    exact (A.c l).right_inv hw
  have hR := T.read_group hT (show t v ∈ (A.c l).source by rw [et]; exact hl) ht hdt
  have h0 : RealGroupAt H (fun _ : B × F => (T.ρ p)⁻¹) v :=
    ⟨continuousAt_const,fun _ _ => differentiableAt_const _⟩
  apply (h0.mul hR hg).2 k
  simp only [Function.comp_apply,et,T.read_action pr p hx,inv_mul_cancel_left,hk]

end AdaptedChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
