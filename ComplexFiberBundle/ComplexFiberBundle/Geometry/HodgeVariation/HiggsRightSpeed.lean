import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {f g : ℂ → G} {t : ℂ}

/-- Normalize on the right to move the central group element to the identity. -/
def rightChart (H : Charts G Z η) (e : η) (f : ℂ → G) (t s : ℂ) : Z :=
  H.c e (f s * (f t)⁻¹)

def rightSpeed (H : Charts G Z η) (e : η) (f : ℂ → G) (t : ℂ) :=
  deriv (rightChart H e f t) t

structure RightArc (H : Charts G Z η) (e : η) (f : ℂ → G) (t : ℂ) : Prop where
  cont : ContinuousAt f t
  diff : DifferentiableAt ℂ (rightChart H e f t) t

omit [IsTopologicalGroup G] in
theorem right_at_center (H : Charts G Z η) (e : η) (f : ℂ → G) (t : ℂ) :
    rightChart H e f t t = H.c e 1 := by simp [rightChart]

theorem RightArc.near (hf : RightArc H e f t) (hc : ComplexSemisimple H e) :
    ∀ᶠ s in 𝓝 t, (H.c e).symm (rightChart H e f t s) = f s * (f t)⁻¹ := by
  have h : ContinuousAt (fun s => f s * (f t)⁻¹) t := hf.cont.mul continuousAt_const
  have hm : f t * (f t)⁻¹ ∈ (H.c e).source := by rw [mul_inv_cancel]; exact hc.identityChart
  filter_upwards [h.eventually ((H.c e).open_source.mem_nhds hm)] with s hs
  exact (H.c e).left_inv hs

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem pair_derivative {m : Z × Z → Z} {x y : Z} (hd : DifferentiableAt ℂ m (x,y))
    (v w : Z) :
    fderiv ℂ m (x,y) (v,w) = fderiv ℂ (fun z => m (z,y)) x v +
      fderiv ℂ (fun z => m (x,z)) y w := by
  have h₁ : HasFDerivAt (fun z => (z,y)) (ContinuousLinearMap.inl ℂ Z Z) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℂ) y x)
  have h₂ : HasFDerivAt (fun z => (x,z)) (ContinuousLinearMap.inr ℂ Z Z) y :=
    (hasFDerivAt_const (𝕜 := ℂ) x y).prodMk (hasFDerivAt_id _)
  have d₁ : HasFDerivAt (fun z => m (z,y))
      ((fderiv ℂ m (x,y)).comp (ContinuousLinearMap.inl ℂ Z Z)) x :=
    hd.hasFDerivAt.comp x h₁
  have d₂ : HasFDerivAt (fun z => m (x,z))
      ((fderiv ℂ m (x,y)).comp (ContinuousLinearMap.inr ℂ Z Z)) y :=
    hd.hasFDerivAt.comp y h₂
  rw [d₁.fderiv,d₂.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

def chartProduct (H : Charts G Z η) (e : η) (x : Z × Z) : Z :=
  H.c e ((H.c e).symm x.1 * (H.c e).symm x.2)

omit [IsTopologicalGroup G] in
theorem chartProduct_derivative (hc : ComplexSemisimple H e) :
    HasFDerivAt (chartProduct H e)
      (ContinuousLinearMap.fst ℂ Z Z + ContinuousLinearMap.snd ℂ Z Z)
      (H.c e 1,H.c e 1) := by
  let x := H.c e 1
  have hm : x ∈ (H.c e).target := (H.c e).map_source hc.identityChart
  have he : (H.c e).symm x = 1 := (H.c e).left_inv hc.identityChart
  have hd : DifferentiableAt ℂ (chartProduct H e) (x,x) :=
    hc.mult e e e x x hm hm (by rw [he,one_mul]; exact hc.identityChart)
  have h₁ : (fun z => chartProduct H e (z,x)) =ᶠ[𝓝 x] id := by
    filter_upwards [(H.c e).open_target.mem_nhds hm] with z hz
    simp only [chartProduct,he,mul_one,(H.c e).right_inv hz,id_eq]
  have h₂ : (fun z => chartProduct H e (x,z)) =ᶠ[𝓝 x] id := by
    filter_upwards [(H.c e).open_target.mem_nhds hm] with z hz
    simp only [chartProduct,he,one_mul,(H.c e).right_inv hz,id_eq]
  have ht : fderiv ℂ (chartProduct H e) (x,x) =
      ContinuousLinearMap.fst ℂ Z Z + ContinuousLinearMap.snd ℂ Z Z := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    rw [pair_derivative hd,h₁.fderiv_eq,h₂.fderiv_eq,fderiv_id]
    rfl
  rw [← ht]
  exact hd.hasFDerivAt

theorem RightArc.product_speed (hf : RightArc H e f t) (hg : RightArc H e g t)
    (hc : ComplexSemisimple H e) :
    rightSpeed H e (fun s => f s * g s) t =
      rightSpeed H e f t + adjointAt H e (f t) (rightSpeed H e g t) := by
  let a := rightChart H e f t
  let b := rightChart H e g t
  let c := conjugateChart H e (f t)
  have h₁ : HasFDerivAt c (adjointAt H e (f t)) (b t) := by
    rw [show b t = H.c e 1 from right_at_center H e g t]
    exact hc.conjugate_derivative _
  have hb := h₁.comp_hasDerivAt t hg.diff.hasDerivAt
  have h₂ : HasFDerivAt (chartProduct H e)
      (ContinuousLinearMap.fst ℂ Z Z + ContinuousLinearMap.snd ℂ Z Z)
      (a t,c (b t)) := by
    unfold a b c
    rw [right_at_center,right_at_center,hc.conjugate_center]
    exact chartProduct_derivative hc
  have hm := h₂.comp_hasDerivAt t (hf.diff.hasDerivAt.prodMk hb)
  unfold rightSpeed
  apply HasDerivAt.deriv
  apply hm.congr_of_eventuallyEq
  have hn : ∀ᶠ z in 𝓝 (rightChart H e g t t),
      (H.c e).symm (conjugateChart H e (f t) z) =
        f t * (H.c e).symm z * (f t)⁻¹ := by
    rw [right_at_center]
    exact hc.conjugate_near (f t)
  filter_upwards [hf.near hc,hg.near hc,hg.diff.continuousAt.eventually hn]
    with s hs hs' hs''
  change H.c e (f s * g s * (f t * g t)⁻¹) = H.c e
    ((H.c e).symm (rightChart H e f t s) *
      (H.c e).symm (conjugateChart H e (f t) (rightChart H e g t s)))
  rw [hs,hs'',hs',mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel_left]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
