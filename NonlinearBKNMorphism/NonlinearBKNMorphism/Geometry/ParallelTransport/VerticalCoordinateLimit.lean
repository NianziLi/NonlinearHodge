import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalComposition

/-! # Passage to the vertical intertwining identity and return to the original chart -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {C P h a H : ℕ → ℝ} {D : ℝ} {U : Set (TotalModel n m)}
    {J : ℕ → Field n m} {u : ℕ → TotalModel n m → Coord m}
    {e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)}
    {x : TotalModel n m} {F : TotalModel n m → TotalModel n m}

def Solves (J : Field n m) (F : TotalModel n m → TotalModel n m)
    (x : TotalModel n m) : Prop :=
  (F x).1 = x.1 ∧ (fderiv ℝ F x).IsInvertible ∧
    ∀ w : Coord m, fderiv ℝ F x (0,J x w) = (0,Complex.I • (fderiv ℝ F x (0,w)).2)

private theorem tends_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℕ → A →L[ℝ] B} {y : ℕ → A}
    {L : A →L[ℝ] B} {z : A} (hf : Tendsto f atTop (𝓝 L)) (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun i => f i (y i)) atTop (𝓝 (L z)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (L,z)).comp (hf.prodMk_nhds hy)

theorem Iteration.limit_solves (v : Iteration C D P h a H J u e)
    (hx : ‖x‖ ≤ 1/8)
    (hl : Tendsto (fun i => orbit u i x) atTop (𝓝 (F x)))
    (hd : Tendsto (fun i => fderiv ℝ (orbit u i) x) atTop (𝓝 (fderiv ℝ F x))) :
    Solves (J 0) F x := by
  refine ⟨tendsto_nhds_unique hl.fst_nhds ?_,?_,?_⟩
  · exact (tendsto_const_nhds (x := x.1)).congr (fun i => (orbit_base u i x).symm)
  · apply FiberSmoothing.invertible_near_id
    refine le_of_tendsto ((hd.sub (tendsto_const_nhds)).norm) (Eventually.of_forall ?_)
    intro i
    exact (v.orbit_derivative hx i).trans (by linarith [(radius_bounds i).1,(radius_bounds i).2.1,(radius_bounds i).2.2.1,(radius_bounds i).2.2.2.1])
  · intro w
    have h₁ := tends_apply hd (tendsto_const_nhds (x := ((0:Coord n),J 0 x w)))
    have h₂ := tends_apply hd (tendsto_const_nhds (x := ((0:Coord n),w)))
    have h₃ := tends_apply (v.orbit_tensors hx) h₂.snd_nhds
    exact tendsto_nhds_unique h₁ (((tendsto_const_nhds (x := (0:Coord n))).prodMk_nhds
      h₃).congr (fun i => (v.orbit_change hx i w).symm))

def zoomIn (c : FiberEquiv m) (r : ℝ) (p q : TotalModel n m) :=
  r⁻¹ • act c (q-p)

def restore (c : FiberEquiv m) (r : ℝ) (p : TotalModel n m)
    (F : TotalModel n m → TotalModel n m) (q : TotalModel n m) :=
  p + r • F (zoomIn c r p q)

theorem restore_smooth (c : FiberEquiv m) (r : ℝ) (p : TotalModel n m)
    (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (restore c r p F) := by
  unfold restore zoomIn
  fun_prop

theorem restore_deriv (c : FiberEquiv m) {r : ℝ} (hr : 0 < r) (p q : TotalModel n m)
    (hf : ContDiff ℝ ∞ F) :
    fderiv ℝ (restore c r p F) q =
      (fderiv ℝ F (zoomIn c r p q)).comp (act c).toContinuousLinearMap := by
  have hz : HasFDerivAt (zoomIn c r p) (r⁻¹ • (act c).toContinuousLinearMap) q := by
    have h := ((act c).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)).const_smul r⁻¹
    exact h
  have hg := ((((hf.differentiable (by simp) _).hasFDerivAt.comp q hz).const_smul r).const_add p)
  refine hg.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro z
  simp [smul_inv_smul₀ hr.ne']

theorem restore_solves (c : FiberEquiv m) {r : ℝ} (hr : 0 < r) (p q : TotalModel n m)
    (hf : ContDiff ℝ ∞ F) {K : Field n m}
    (hs : Solves (fun y => rotate c K (act c p + r • y)) F (zoomIn c r p q)) :
    Solves K (restore c r p F) q := by
  obtain ⟨hb,hi,he⟩ := hs
  unfold Solves
  rw [restore_deriv c hr _ _ hf]
  refine ⟨?_,?_,?_⟩
  · rw [restore,Prod.fst_add,Prod.smul_fst,hb]
    change p.1 + r • r⁻¹ • (q.1-p.1) = q.1
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  · obtain ⟨d,hd⟩ := hi
    rw [← hd]
    exact ⟨(act c).trans d,rfl⟩
  · intro w
    have hw := he (c w)
    have eq : act c p + r • zoomIn c r p q = act c q := by
      rw [zoomIn,smul_inv_smul₀ hr.ne',map_sub,add_sub_cancel]
    dsimp only at hw
    rw [eq,rotate_apply,act_back,ContinuousLinearEquiv.symm_apply_apply] at hw
    exact hw


theorem local_vertical_chart {K : Field n m} {p : TotalModel n m}
    (hf : ContDiff ℝ ∞ F) (hp : p ∈ U) (ho : IsOpen U)
    (hs : ∀ x ∈ U, Solves K F x) :
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m), p ∈ e.source ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
        ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : Coord m,
        fderiv ℝ e x (0,K x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2) := by
  have h (q) (hq : q ∈ U) : ∃ d : TotalModel n m ≃L[ℝ] TotalModel n m,
      HasFDerivAt F d.toContinuousLinearMap q := by
    obtain ⟨d,hd⟩ := (hs q hq).2.1
    exact ⟨d,hd.symm ▸ (hf.differentiable (by simp) q).hasFDerivAt⟩
  obtain ⟨d,hd⟩ := h p hp
  let e := hf.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  have he : p ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e.restrOpen U ho,⟨he,hp⟩,fun _ hx => hx.2,?_⟩
  intro q hq
  obtain ⟨b,_,eq⟩ := hs q hq.2
  refine ⟨b,hf.contDiffAt,?_,eq⟩
  obtain ⟨l,hl⟩ := h q hq.2
  change ContDiffAt ℝ ∞ e.symm (e q)
  exact e.contDiffAt_symm (f₀' := l) (e.map_source hq.1)
    (by rw [e.left_inv hq.1]; exact hl) (by rw [e.left_inv hq.1]; exact hf.contDiffAt)

theorem normalized_to_local {K : Field n m} {p : TotalModel n m} (c : FiberEquiv m)
    {r : ℝ} (hr : 0 < r) (ho : IsOpen U) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ F)
    (hs : ∀ x : TotalModel n m, ‖x‖ < 1/16 →
      Solves (fun y => rotate c K (act c p + r • y)) F x) :
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m), p ∈ e.source ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
        ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : Coord m,
        fderiv ℝ e x (0,K x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2) := by
  let V := U ∩ {q | ‖zoomIn c r p q‖ < 1/16}
  have hV : IsOpen V := ho.inter (isOpen_lt (by unfold zoomIn; fun_prop) continuous_const)
  have pv : p ∈ V := ⟨hp,by simp [zoomIn]⟩
  obtain ⟨e,he,sub,h⟩ := local_vertical_chart (K := K) (restore_smooth c r p hf) pv hV
    (fun q hq => restore_solves c hr p q hf (hs _ hq.2))
  exact ⟨e,he,fun q hq => (sub hq).1,h⟩

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
