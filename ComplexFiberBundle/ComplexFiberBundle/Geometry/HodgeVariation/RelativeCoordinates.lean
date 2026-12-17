import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private theorem inverse_smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (ho : IsOpen U) {p : E} (hp : p ∈ U)
    {f : E → F} (hs : ∀ q ∈ U, ContDiffAt ℝ ∞ f q)
    (hi : (fderiv ℝ f p).IsInvertible) :
    ∃ c : OpenPartialHomeomorph E F, p ∈ c.source ∧ c.source ⊆ U ∧
      (∀ y, c y = f y) ∧ (∀ q ∈ c.source, ContDiffAt ℝ ∞ c.symm (c q)) := by
  have hh := (hs p hp).fderiv_right (m := 0) (by simp)
  have ht := hh.continuousAt.tendsto.eventually hi.eventually_nhds
  obtain ⟨V,hV,oV,hpV⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hp) ht)
  obtain ⟨A,hA⟩ := hi
  have hd : HasFDerivAt f (A : E →L[ℝ] F) p := by
    rw [hA]
    exact ((hs p hp).differentiableAt (by simp)).hasFDerivAt
  let e := (hs p hp).toOpenPartialHomeomorph f hd (by simp)
  refine ⟨e.restrOpen V oV,⟨(hs p hp).mem_toOpenPartialHomeomorph_source hd (by simp),hpV⟩,
    fun _ h => (hV h.2).1,fun _ => rfl,?_⟩
  intro q hq
  obtain ⟨B,hB⟩ := (hV hq.2).2
  have hc := hs q (hV hq.2).1
  change ContDiffAt ℝ ∞ e.symm (e q)
  apply e.contDiffAt_symm (e.map_source hq.1) (f₀' := B)
  · rw [e.left_inv hq.1,hB]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  · rw [e.left_inv hq.1]
    exact hc

theorem relative_chain_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : OpenPartialHomeomorph E F) {p : E} (hp : p ∈ C.source)
    (hc : ContDiffAt ℝ ∞ C p) (hi : ContDiffAt ℝ ∞ C.symm (C p)) (v : E) :
    fderiv ℝ C.symm (C p) (fderiv ℝ C p v) = v := by
  have he : C.symm ∘ C =ᶠ[𝓝 p] id :=
    (C.open_source.eventually_mem hp).mono fun _ hx => C.left_inv hx
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hi.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    fderiv_id] at h
  exact DFunLike.congr_fun h v

private theorem relative_bijective (D : (W × (ℝ × ℝ)) →L[ℝ] ℂ)
    (J : (W × (ℝ × ℝ)) →L[ℝ] (W × (ℝ × ℝ)))
    (hj : ∀ x, (J x).1 = Complex.I • x.1)
    (hc : ∀ x, D (J x) = Complex.I * D x)
    {v : W × (ℝ × ℝ)} (hv : v.1 = 0) (hn : D v ≠ 0) :
    ((ContinuousLinearMap.fst ℝ W (ℝ × ℝ)).prod D).IsInvertible := by
  let L := (ContinuousLinearMap.fst ℝ W (ℝ × ℝ)).prod D
  have hz (z : ℂ) : ∃ x, L x = (0,z) := by
    let a := z / D v
    refine ⟨a.re • v + a.im • J v,?_⟩
    change ((a.re • v + a.im • J v).1,D (a.re • v + a.im • J v)) = (0,z)
    apply Prod.ext
    · simp [hj,hv]
    · change D (a.re • v + a.im • J v) = z
      rw [map_add,map_smul,map_smul,hc,Complex.real_smul,Complex.real_smul,
        ← mul_assoc,← add_mul,Complex.re_add_im]
      exact div_mul_cancel₀ z hn
  have hs : Function.Surjective L.toLinearMap := by
    rintro ⟨w,z⟩
    obtain ⟨x,hx⟩ := hz (z - D (w,0))
    refine ⟨(w,0) + x,?_⟩
    change L ((w,0) + x) = _
    rw [map_add,hx]
    change (w,D (w,0)) + (0,z - D (w,0)) = _
    ext <;> simp
  have he : Module.finrank ℝ (W × (ℝ × ℝ)) = Module.finrank ℝ (W × ℂ) :=
    ((ContinuousLinearEquiv.refl ℝ W).prodCongr
      Complex.equivRealProdCLM.symm).toLinearEquiv.finrank_eq
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hb,hs⟩).toContinuousLinearEquiv,rfl⟩


/-- A local integrable structure projecting complex linearly to the base
has complex coordinates with the prescribed first projection. -/
theorem relative_coordinates {U : Set (W × (ℝ × ℝ))} {p : W × (ℝ × ℝ)}
    {J : (W × (ℝ × ℝ)) → (W × (ℝ × ℝ)) →L[ℝ] (W × (ℝ × ℝ))}
    (ho : IsOpen U) (hp : p ∈ U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, nijenhuis J q v w = 0)
    (hb : ∀ q ∈ U, ∀ v, (J q v).1 = Complex.I • v.1) :
    ∃ E : OpenPartialHomeomorph (W × (ℝ × ℝ)) (W × ℂ),
      p ∈ E.source ∧ E.source ⊆ U ∧ (∀ q, (E q).1 = q.1) ∧
      ∀ q ∈ E.source, ContDiffAt ℝ ∞ E q ∧ ContDiffAt ℝ ∞ E.symm (E q) ∧
        ∀ v, fderiv ℝ E q (J q v) = Complex.I • fderiv ℝ E q v := by
  let _ := FiniteDimensional.completeSpace ℂ W
  let m := Module.finrank ℂ (W × ℂ)
  let P := (ContinuousLinearEquiv.refl ℝ W).prodCongr Complex.equivRealProdCLM.symm
  let Q := (Module.finBasis ℂ (W × ℂ)).equivFun.toContinuousLinearEquiv
  let A : (W × (ℝ × ℝ)) ≃L[ℝ] (Fin m → ℂ) := P.trans
    ((Q.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv)
  obtain ⟨C,hpC,hCU,HC⟩ := complexCoordinates A ho hp hJ hs hn
  let v : W × (ℝ × ℝ) := (0,1,0)
  obtain ⟨i,hi⟩ : ∃ i, fderiv ℝ C p v i ≠ 0 := by
    by_contra! h
    have hz : fderiv ℝ C p v = 0 := funext h
    have ht := relative_chain_inverse C hpC (HC p hpC).1 (HC p hpC).2.1 v
    rw [hz,map_zero] at ht
    exact zero_ne_one (congrArg (fun y : W × (ℝ × ℝ) => y.2.1) ht)
  let l : (Fin m → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  let F := fun x : W × (ℝ × ℝ) => (x.1,l (C x))
  have hF (q) (hq : q ∈ C.source) : ContDiffAt ℝ ∞ F q :=
    contDiffAt_fst.prodMk (l.contDiff.contDiffAt.comp q (HC q hq).1)
  have hd (q) (hq : q ∈ C.source) :
      fderiv ℝ F q = (ContinuousLinearMap.fst ℝ W (ℝ × ℝ)).prod
        (l.comp (fderiv ℝ C q)) :=
    (hasFDerivAt_fst.prodMk (l.hasFDerivAt.comp q
      (((HC q hq).1.differentiableAt (by simp)).hasFDerivAt))).fderiv
  have he (q) (hq : q ∈ C.source) (x) :
      l (fderiv ℝ C q (J q x)) = Complex.I * l (fderiv ℝ C q x) := by
    rw [(HC q hq).2.2]
    rfl
  have hinv : (fderiv ℝ F p).IsInvertible := by
    rw [hd p hpC]
    exact relative_bijective _ (J p) (hb _ hp) (he _ hpC) (v := v) rfl hi
  obtain ⟨E,hpE,hEC,hEF,hE⟩ := inverse_smooth C.open_source hpC hF hinv
  have h : ⇑E = F := funext hEF
  refine ⟨E,hpE,hEC.trans hCU,fun q => congrArg Prod.fst (hEF q),?_⟩
  intro q hq
  refine ⟨by rw [h]; exact hF q (hEC hq),hE q hq,?_⟩
  intro x
  rw [h,hd q (hEC hq)]
  exact Prod.ext (hb q (hCU (hEC hq)) x) (he q (hEC hq) x)

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
