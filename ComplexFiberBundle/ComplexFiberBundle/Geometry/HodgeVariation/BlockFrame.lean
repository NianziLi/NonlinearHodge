import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]


variable {A : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {σ : ℂ × Coord n → P} {x : ℂ × Coord n}
    {H : Charts G Z η} {e : η}

theorem form_apply_I (h : fixedPair A H e F (u x.2))
    {i : ι} {p : E} (hp : p ∈ (A.c i).target) (w : E) :
    (u x.2).Φ i p ((u x.2).J i p w) = Complex.I • (u x.2).Φ i p w := by
  obtain ⟨C,_⟩ := h.1.coordinates 0 (mem_univ _) i p hp
  have hJ := C.complexStructure _ C.mem (0,w)
  have ht : total (0 : ι → Coord 0 × E → Coord 0 →L[ℝ] E)
      (fun j (q : Coord 0 × E) => (u x.2).J j q.2) i (0,p) (0,w) =
      (0,(u x.2).J i p w) := by simp [total]
  rw [ht] at hJ
  have hv (v : E) := C.relativeForm _ C.mem v
  exact (hv _).trans (by rw [hJ]; exact (map_smul _ _ _).trans (congrArg _ (hv w).symm))

theorem SectionAt.same_coeff (hs : SectionAt A u σ x)
    (h : fixedPair A H e F (u x.2)) {i j : ι}
    (hi : σ x ∈ (A.c i).source) (hj : σ x ∈ (A.c j).source) :
    coeff A u i σ x = coeff A u j σ x := by
  let g := A.c j ∘ (A.c i).symm
  have hm : (A.c i).symm (A.c i (σ x)) ∈ (A.c j).source := by
    rwa [(A.c i).left_inv hi]
  have he : ((A.c j) ∘ σ) =ᶠ[𝓝 x] g ∘ ((A.c i) ∘ σ) := by
    filter_upwards [hs.1 ((A.c i).open_source.mem_nhds hi)] with z hz
    exact congrArg (A.c j) ((A.c i).left_inv hz).symm
  have hd := (A.change i j _ ((A.c i).map_source hi) hm).differentiableAt (by simp)
  have ht := h.1.formOverlap 0 (mem_univ _) i j _ ((A.c i).map_source hi) hm
    (fderiv ℝ (A.c i ∘ σ) x (1,0))
  unfold coeff
  rw [he.fderiv_eq, fderiv_comp x hd ((hs.2 i hi).1.differentiableAt (by simp))]
  simpa only [g, Function.comp_apply,(A.c i).left_inv hi, ContinuousLinearMap.comp_apply] using ht

theorem SectionAt.frame (hs : SectionAt A u σ x)
    (h : fixedPair A H e F (u x.2)) {i : ι} (hi : σ x ∈ (A.c i).source)
    (c : OpenPartialHomeomorph S ℂ) (hz : x.1 ∈ c.target)
    (hp : A.π (σ x) = c.symm x.1) :
    inFrame A c (u x.2) (fun z => σ (z,x.2)) x.1 (coeff A u i σ x) := by
  let r : ℂ → ℂ × Coord n := fun z => (z,x.2)
  let L := ContinuousLinearMap.inl ℝ ℂ (Coord n)
  have hr : HasFDerivAt r L x.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) (x := x.1)).prodMk (hasFDerivAt_const x.2 x.1)
  refine ⟨hz,hp,hs.1.comp hr.continuousAt,?_⟩
  intro j hj
  have hd := ((hs.2 j hj).1.differentiableAt (by simp)).hasFDerivAt.comp x.1 hr
  refine ⟨hd.differentiableAt,?_⟩
  intro v
  let d := fderiv ℝ (A.c j ∘ σ) x
  have hdv (w : ℂ) : fderiv ℝ (A.c j ∘ fun z => σ (z,x.2)) x.1 w = d (w,0) := by
    change fderiv ℝ ((A.c j ∘ σ) ∘ r) x.1 w = _
    rw [hd.fderiv]
    rfl
  rw [hdv,hdv,hs.same_coeff h hi hj]
  refine ⟨?_,?_⟩
  · change d (Complex.I * v,0) = (u x.2).J j (A.c j (σ x)) (d (v,0))
    simpa only [Prod.smul_mk,smul_zero,smul_eq_mul,d] using (hs.2 j hj).2 (v,0)
  · have hv : ((v,0) : ℂ × Coord n) =
        v.re • ((1,0) : ℂ × Coord n) + v.im • (Complex.I • ((1,0) : ℂ × Coord n)) := by
      ext <;> simp [Complex.real_smul]
    change (u x.2).Φ j (A.c j (σ x)) (d (v,0)) = v • (u x.2).Φ j (A.c j (σ x)) (d (1,0))
    have hI : d (Complex.I • ((1,0) : ℂ × Coord n)) =
        (u x.2).J j (A.c j (σ x)) (d (1,0)) := (hs.2 j hj).2 _
    rw [hv,map_add,map_smul,map_smul,hI,map_add,map_smul,map_smul,
      form_apply_I h ((A.c j).map_source hj)]
    simp only [← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
