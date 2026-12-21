import NonlinearBKNMorphism.Geometry.HodgeVariation.SliceNijenhuis

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Add the unique point of the zero-dimensional complex base. -/
private def zeroBase (m : ℕ) : Coord m ≃L[ℝ] TotalModel 0 m where
  toFun := fun x => (0,x)
  invFun := Prod.snd
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd

private def transport (A : E ≃L[ℝ] Coord m) (J : E → E →L[ℝ] E) :
    Field 0 m :=
  fun z => (A.arrowCongr A) (J (A.symm z.2))

/-- Constant real linear changes of frame transport the whole tensor. -/
private theorem transport_tensor (A : E ≃L[ℝ] Coord m)
    {J : E → E →L[ℝ] E} {x : TotalModel 0 m}
    (h : DifferentiableAt ℝ J (A.symm x.2)) (v w : Coord m) :
    verticalNijenhuis (transport A J) x v w =
      A (nijenhuis J (A.symm x.2) (A.symm v) (A.symm w)) := by
  let P := (A.trans (zeroBase m)).symm
  have hd : HasFDerivAt (transport A J)
      ((A.arrowCongr A).toContinuousLinearMap.comp
        ((fderiv ℝ J (A.symm x.2)).comp P.toContinuousLinearMap)) x :=
    (A.arrowCongr A).hasFDerivAt.comp x (h.hasFDerivAt.comp x P.hasFDerivAt)
  have hp (b : Coord m) : P.toContinuousLinearMap (0,b) = A.symm b := rfl
  unfold verticalNijenhuis nijenhuis
  rw [hd.fderiv]
  simp only [transport,ContinuousLinearMap.comp_apply,hp,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.arrowCongr_apply,ContinuousLinearEquiv.symm_apply_apply,
    map_add,map_sub]

/-- Smooth complex coordinates around a point in a real vector space
equipped with an integrable almost complex structure on an open set.
The linear equivalence fixes only the real dimension. -/
theorem complexCoordinates (A : E ≃L[ℝ] (Fin m → ℂ)) {U : Set E}
    {J : E → E →L[ℝ] E} {p : E} (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, nijenhuis J q v w = 0) :
    ∃ C : OpenPartialHomeomorph E (Fin m → ℂ), p ∈ C.source ∧
      C.source ⊆ U ∧ ∀ x ∈ C.source, ContDiffAt ℝ ∞ C x ∧
        ContDiffAt ℝ ∞ C.symm (C x) ∧ ∀ v,
        fderiv ℝ C x (J x v) = Complex.I • fderiv ℝ C x v := by
  let P := A.trans (zeroBase m)
  let Q := (zeroBase m).symm
  let V := P.symm ⁻¹' U
  have oV : IsOpen V := ho.preimage P.symm.continuous
  have hV : P p ∈ V := by
    change P.symm (P p) ∈ U
    rwa [P.symm_apply_apply]
  have sm : ContDiffOn ℝ ∞ (transport A J) V :=
    (A.arrowCongr A).contDiff.comp_contDiffOn
      (hJ.comp P.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have sq (q : TotalModel 0 m) (hq : q ∈ V) (v : Coord m) :
      transport A J q (transport A J q v) = -v := by
    change A.symm q.2 ∈ U at hq
    simp only [transport,ContinuousLinearEquiv.arrowCongr_apply,A.symm_apply_apply,
      hs _ hq,map_neg,A.apply_symm_apply]
  have nv (q : TotalModel 0 m) (hq : q ∈ V) (v w : Coord m) :
      verticalNijenhuis (transport A J) q v w = 0 := by
    change A.symm q.2 ∈ U at hq
    rw [transport_tensor A ((hJ.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)),
      hn _ hq,map_zero]
  obtain ⟨e,he,hes,heq⟩ := verticalComplexCoordinates oV hV sm sq nv
  let C := P.toHomeomorph.toOpenPartialHomeomorph.trans
    (e.trans Q.toHomeomorph.toOpenPartialHomeomorph)
  refine ⟨C,⟨mem_univ _,he,mem_univ _⟩,?_,?_⟩
  · intro x hx
    have h : P.symm (P x) ∈ U := hes hx.2.1
    rwa [P.symm_apply_apply] at h
  intro x hx
  obtain ⟨_,hf,hg,h⟩ := heq (P x) hx.2.1
  refine ⟨Q.contDiff.contDiffAt.comp x (hf.comp x P.contDiff.contDiffAt),?_,?_⟩
  · change ContDiffAt ℝ ∞ (P.symm ∘ e.symm ∘ Q.symm) (Q (e (P x)))
    apply P.symm.contDiff.contDiffAt.comp
    apply ContDiffAt.comp _ _ Q.symm.contDiff.contDiffAt
    rw [Q.symm_apply_apply]
    exact hg
  intro v
  have hd : HasFDerivAt C (Q.toContinuousLinearMap.comp
      ((fderiv ℝ e (P x)).comp P.toContinuousLinearMap)) x :=
    Q.hasFDerivAt.comp x ((hf.differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt)
  have hv : transport A J (P x) (A v) = A (J x v) := by
    change A (J (A.symm (A x)) (A.symm (A v))) = _
    rw [A.symm_apply_apply,A.symm_apply_apply]
  have hw := h (A v)
  rw [hv] at hw
  rw [hd.fderiv]
  exact congrArg Prod.snd hw

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
