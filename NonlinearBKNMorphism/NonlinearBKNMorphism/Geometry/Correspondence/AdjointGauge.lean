import NonlinearBKNMorphism.Geometry.Correspondence.GroupAdjoint

/-!
# Differentiating the inverse adjoint action

In the centered chart the identity `g (g⁻¹ h g) = h g` identifies the
derivative of the inverse adjoint with the negative of the bracket in
Lemma 2.32. This gives the gauge change of a covariantly holomorphic
coefficient for a general complex Lie group.
-/

noncomputable section

open Filter ChartedSpace IsManifold
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics

namespace NonlinearBKNMorphism.Dolbeault

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u

section Product

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]

private def leftD (M : L × L → L) (x : L) : L →L[ℂ] L :=
  fderiv ℂ (fun y => M (x,y)) 0

private def rightD (M : L × L → L) (x : L) : L →L[ℂ] L :=
  fderiv ℂ (fun y => M (y,x)) 0

private theorem leftD_deriv {M : L × L → L} (h : ContDiffAt ℂ ∞ M (0,0)) :
    HasFDerivAt (leftD M)
      (((ContinuousLinearMap.compL ℂ L (L × L) L).flip (ContinuousLinearMap.inr ℂ L L)).comp
        ((fderiv ℂ (fderiv ℂ M) (0,0)).comp (ContinuousLinearMap.inl ℂ L L))) 0 := by
  let C := (ContinuousLinearMap.compL ℂ L (L × L) L).flip (ContinuousLinearMap.inr ℂ L L)
  have i : HasFDerivAt (fun y : L => (y,(0 : L))) (ContinuousLinearMap.inl ℂ L L) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have d := ((h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  refine (C.hasFDerivAt.comp 0 (d.comp (f := fun y : L => (y,(0 : L))) 0 i)).congr_of_eventuallyEq ?_
  filter_upwards [i.continuousAt.eventually ((h.of_le (m := 1) (by simp)).eventually
    (by simp))] with x hx
  have j : HasFDerivAt (fun y : L => (x,y)) (ContinuousLinearMap.inr ℂ L L) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp 0 j).fderiv

/-- Differentiate the two translations in the conjugation identity. -/
private theorem inverse_bracket {M : L × L → L} (h : ContDiffAt ℂ ∞ M (0,0))
    (l : (fun y => M (y,0)) =ᶠ[𝓝 0] id) (r : (fun y => M (0,y)) =ᶠ[𝓝 0] id)
    {B : L → L →L[ℂ] L} (hb : DifferentiableAt ℂ B 0)
    (e : (fun x => (leftD M x).comp (B x)) =ᶠ[𝓝 0] rightD M)
    (u v : L) : fderiv ℂ B 0 u v = -algebraBracket M u v := by
  let I := ContinuousLinearMap.inl ℂ L L
  let J := ContinuousLinearMap.inr ℂ L L
  let K := fderiv ℂ M
  let D := fderiv ℂ K (0,0)
  let C := (ContinuousLinearMap.compL ℂ L (L × L) L).flip I
  have j : HasFDerivAt (fun y : L => ((0 : L),y)) J 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hk : HasFDerivAt K D (0,0) :=
    ((h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have near := j.continuousAt.eventually ((h.of_le (m := 1) (by simp)).eventually (by simp))
  have hr : HasFDerivAt (rightD M) (C.comp (D.comp J)) 0 := by
    refine (C.hasFDerivAt.comp 0 (hk.comp 0 j)).congr_of_eventuallyEq ?_
    filter_upwards [near] with x hx
    have i : HasFDerivAt (fun y => (y,x)) I 0 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp 0 i).fderiv
  have r0 : rightD M 0 = ContinuousLinearMap.id ℂ L :=
    l.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  have l0 : leftD M 0 = ContinuousLinearMap.id ℂ L :=
    r.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  have b0 : B 0 = ContinuousLinearMap.id ℂ L := by
    have t : (leftD M 0).comp (B 0) = rightD M 0 := e.self_of_nhds
    rw [l0,r0] at t
    exact t
  have q := (((leftD_deriv h).clm_comp hb.hasFDerivAt).congr_of_eventuallyEq e.symm).unique hr
  rw [l0,b0] at q
  have s : fderiv ℂ B 0 u v + D (I u) (J v) = D (J u) (I v) :=
    congrArg (fun A : L →L[ℂ] L →L[ℂ] L => A u v) q
  have aux (w z : L) :
      fderiv ℂ (fun x => rightD M x w) 0 z = D (J z) (I w) :=
    congrArg (fun A : L →L[ℂ] L => A z)
      ((ContinuousLinearMap.apply ℂ L w).hasFDerivAt.comp 0 hr).fderiv
  have ht (w : L) : (fun x => tau M x w) =ᶠ[𝓝 0] fun x => rightD M x (-w) := by
    filter_upwards [near] with x hx using (negative_slice M x w
      (hx.differentiableAt one_ne_zero)).symm
  rw [algebraBracket,neg_neg,fieldBracket_congr (ht u) (ht v),fieldBracket,r0,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,aux,aux]
  simp only [map_neg,neg_apply,neg_neg]
  exact eq_sub_of_add_eq (by
    rw [← show D (I u) (J v) = D (J v) (I u) from h.isSymmSndFDerivAt (by simp) _ _]
    exact s)

end Product

section LieGroup

variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

private theorem decode_unit_smooth :
    ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (fromCenter G 1) 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have h : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have he : 0 + e 1 ∈ e.target := by
    rw [zero_add]
    exact e.map_source (mem_chart_source _ _)
  have hd : ContDiffAt ℂ ∞ (fun x : G.model => x + e 1) 0 :=
    contDiffAt_id.add contDiffAt_const
  exact (h.contMDiffAt (e.open_target.mem_nhds he)).comp 0 hd.contMDiffAt

private theorem encode_unit_smooth {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    {f : L → G.carrier} {z : L} (h : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,G.model) ∞ f z)
    (e : f z = 1) : ContDiffAt ℂ ∞ (fun w => centered G 1 (f w)) z := by
  let c := chartAt G.model (1 : G.carrier)
  have hc : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c c.source := contMDiffOn_chart
  have hz : f z ∈ c.source := by rw [e]; exact mem_chart_source _ _
  exact ((hc.contMDiffAt (c.open_source.mem_nhds hz)).comp z h).contDiffAt.sub
    (contDiffAt_const (c := c 1))

theorem unitProduct_smooth : ContDiffAt ℂ ∞ (unitProduct G) (0,0) := by
  have hd := decode_unit_smooth G
  have i : ContDiffAt ℂ ∞ (@Prod.fst G.model G.model) (0,0) := contDiffAt_fst
  have j : ContDiffAt ℂ ∞ (@Prod.snd G.model G.model) (0,0) := contDiffAt_snd
  exact encode_unit_smooth G
    ((hd.comp (f := @Prod.fst G.model G.model) (0,0) i.contMDiffAt).mul
      (hd.comp (f := @Prod.snd G.model G.model) (0,0) j.contMDiffAt))
    (by simp only [fromCenter_zero,one_mul])

private theorem conj_smooth (a : G.carrier) : ContDiffAt ℂ ∞ (conjugationAt G a) 0 := by
  have hc (c : G.carrier) :
      ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (fun _ : G.model => c) 0 :=
    contMDiffAt_const
  exact encode_unit_smooth G (((hc a).mul (decode_unit_smooth G)).mul (hc a⁻¹))
    (by simp only [fromCenter_zero,mul_one,mul_inv_cancel])

private theorem inv_conj_smooth : ContDiffAt ℂ ∞
    (fun p : G.model × G.model => conjugationAt G (fromCenter G 1 p.1)⁻¹ p.2) (0,0) := by
  have hd := decode_unit_smooth G
  have i : ContDiffAt ℂ ∞ (@Prod.fst G.model G.model) (0,0) := contDiffAt_fst
  have j : ContDiffAt ℂ ∞ (@Prod.snd G.model G.model) (0,0) := contDiffAt_snd
  have hi := hd.comp (f := @Prod.fst G.model G.model) (0,0) i.contMDiffAt
  have hj := hd.comp (f := @Prod.snd G.model G.model) (0,0) j.contMDiffAt
  exact encode_unit_smooth G ((hi.inv.mul hj).mul hi.inv.inv)
    (by simp only [fromCenter_zero,inv_one,one_mul])

private theorem conj_in_chart (a : G.carrier) : ∀ᶠ z in 𝓝 (0 : G.model),
    a * fromCenter G 1 z * a⁻¹ ∈ (chartAt G.model (1 : G.carrier)).source := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have h : Tendsto (fun z => a * fromCenter G 1 z * a⁻¹)
      (𝓝 (0 : G.model)) (𝓝 (a * 1 * a⁻¹)) :=
    (tendsto_const_nhds.mul (fromCenter_limit G 1)).mul tendsto_const_nhds
  rw [mul_one,mul_inv_cancel] at h
  exact near_source G 1 h

theorem adjointD_mul (a b : G.carrier) :
    adjointD G (a*b) = (adjointD G a).comp (adjointD G b) := by
  have e : conjugationAt G (a*b) =ᶠ[𝓝 0] conjugationAt G a ∘ conjugationAt G b := by
    filter_upwards [conj_in_chart G b] with z hz
    simp only [Function.comp_apply,conjugationAt,fromCenter_centered G 1 _ hz]
    simp only [mul_inv_rev,mul_assoc]
  have h : DifferentiableAt ℂ (conjugationAt G a) (conjugationAt G b 0) := by
    simp only [conjugationAt,fromCenter_zero,mul_one,mul_inv_cancel,centered_self]
    exact (conj_smooth G a).differentiableAt (by simp)
  have d := h.hasFDerivAt.comp 0 ((conj_smooth G b).differentiableAt (by simp)).hasFDerivAt
  have h0 : conjugationAt G b 0 = 0 := by
    simp only [conjugationAt,fromCenter_zero,mul_one,mul_inv_cancel,centered_self]
  rw [h0] at d
  exact e.fderiv_eq.trans d.fderiv

omit [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] in
theorem adjointD_one : adjointD G 1 = ContinuousLinearMap.id ℂ G.model := by
  have e : conjugationAt G 1 =ᶠ[𝓝 0] id := by
    filter_upwards [centered_fromCenter G 1] with z hz
    simpa only [conjugationAt,one_mul,inv_one,mul_one,id] using hz
  exact e.fderiv_eq.trans (hasFDerivAt_id _).fderiv

theorem adjointD_inv_diff :
    DifferentiableAt ℂ (fun z => adjointD G (fromCenter G 1 z)⁻¹) 0 :=
  (leftD_deriv (inv_conj_smooth G)).differentiableAt

theorem localAd_mul (a b : G.carrier) :
    localAd G (a*b) = (localAd G a).comp (localAd G b) := by
  rw [localAd_eq_adjointD,localAd_eq_adjointD,localAd_eq_adjointD,adjointD_mul]

/-- The centered differential of the inverse adjoint is minus the Lie bracket. -/
theorem fderiv_adjointD_inv (u v : G.model) :
    fderiv ℂ (fun z => adjointD G (fromCenter G 1 z)⁻¹) 0 u v =
      -algebraBracket (unitProduct G) u v := by
  have l : (fun y => unitProduct G (y,0)) =ᶠ[𝓝 0] id := by
    filter_upwards [centered_fromCenter G 1] with y hy
    simpa only [unitProduct,fromCenter_zero,mul_one,id] using hy
  have r : (fun y => unitProduct G (0,y)) =ᶠ[𝓝 0] id := by
    filter_upwards [centered_fromCenter G 1] with y hy
    simpa only [unitProduct,fromCenter_zero,one_mul,id] using hy
  refine inverse_bracket (unitProduct_smooth G) l r (adjointD_inv_diff G) ?_ u v
  have i : HasFDerivAt (fun y : G.model => (y,(0 : G.model)))
      (ContinuousLinearMap.inl ℂ G.model G.model) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have near := i.continuousAt.eventually
    (((unitProduct_smooth G).of_le (m := 1) (by simp)).eventually (by simp))
  filter_upwards [near] with x hx
  let a := fromCenter G 1 x
  let c := conjugationAt G a⁻¹
  have e : (fun z => unitProduct G (z,x)) =ᶠ[𝓝 0]
      (fun z => unitProduct G (x,z)) ∘ c := by
    filter_upwards [conj_in_chart G a⁻¹] with z hz
    simp only [Function.comp_apply,c,conjugationAt,unitProduct,fromCenter_centered G 1 _ hz]
    rw [inv_inv]
    change centered G 1 (fromCenter G 1 z * a) =
      centered G 1 (a * (a⁻¹ * fromCenter G 1 z * a))
    rw [← mul_assoc, mul_inv_cancel_left]
  have hc : c 0 = 0 := by
    simp only [c,conjugationAt,fromCenter_zero,mul_one,mul_inv_cancel,centered_self]
  have hd : DifferentiableAt ℂ (fun z => unitProduct G (x,z)) (c 0) := by
    rw [hc]
    have j : HasFDerivAt (fun y : G.model => (x,y)) (ContinuousLinearMap.inr ℂ G.model G.model) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (hx.differentiableAt one_ne_zero).comp 0 j.differentiableAt
  have dc : DifferentiableAt ℂ c 0 := (conj_smooth G a⁻¹).differentiableAt (by simp)
  have hd' := hd.hasFDerivAt.comp 0 dc.hasFDerivAt
  rw [hc] at hd'
  exact (e.fderiv_eq.trans hd'.fderiv).symm

end LieGroup

end NonlinearBKNMorphism.Dolbeault

