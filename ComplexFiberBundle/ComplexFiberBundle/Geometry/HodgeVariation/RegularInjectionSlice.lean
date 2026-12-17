import ComplexFiberBundle.Geometry.HodgeVariation.RegularSubmersionChart

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
namespace RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem detect {w : F} (hw : w ≠ 0) : ∃ R : F →L[ℂ] ℂ, R w ≠ 0 := by
  obtain ⟨R,_,he⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.mpr hw)
  refine ⟨R,?_⟩
  rw [he]
  exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)

omit [FiniteDimensional ℂ E] in
theorem normalize {L : E →L[ℂ] ℂ} (hL : L ≠ 0) : ∃ u, L u = 1 := by
  have h : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_iff_ne_zero.mpr (fun e => hL (by ext x; exact DFunLike.congr_fun e x))
  exact h 1

/-- Straighten one regular component and apply the lower-dimensional
result to the remaining components along its level set. -/
theorem slice_injective {f : E → F} {x : E} (ha : AnalyticAt ℂ f x)
    {U : Set E} (hu : U ∈ 𝓝 x) (hi : InjOn f U)
    (hne : fderiv ℂ f x ≠ 0)
    (ih : ∀ (L : E →L[ℂ] ℂ) (R : F →L[ℂ] ℂ), L ≠ 0 → R ≠ 0 →
      ∀ (g : LinearMap.ker L.toLinearMap → LinearMap.ker R.toLinearMap),
        AnalyticAt ℂ g 0 → ∀ V ∈ 𝓝 0, InjOn g V → Function.Injective (fderiv ℂ g 0)) :
    Function.Injective (fderiv ℂ f x) := by
  let D := fderiv ℂ f x
  obtain ⟨w,hw⟩ : ∃ w, D w ≠ 0 := by
    by_contra! hn
    exact hne (by ext w; exact hn w)
  obtain ⟨R,hr⟩ := detect hw
  let L := R.comp D
  have hR : R ≠ 0 := fun e => hr (by rw [e]; rfl)
  have hL : L ≠ 0 := fun e => hr (show L w = 0 by rw [e]; rfl)
  obtain ⟨u,hu'⟩ := normalize hL
  have df : HasFDerivAt f D x := ha.differentiableAt.hasFDerivAt
  obtain ⟨s,hs,h0,ds,⟨V,hV,hVi⟩,he⟩ := straighten ((R.analyticAt _).comp ha)
    (R.hasFDerivAt.comp _ df) u hu'
  let A := LinearMap.ker L.toLinearMap
  let B := LinearMap.ker R.toLinearMap
  obtain ⟨T,hT⟩ := B.exists_isCompl
  let P := (B.projectionOnto T hT).toContinuousLinearMap
  let j := A.subtypeL
  let b := s ∘ j
  have hb : b 0 = x := by simp [b,j,h0]
  have ab : AnalyticAt ℂ b 0 := by
    have hsj : AnalyticAt ℂ s (j 0) := by rwa [map_zero]
    exact hsj.comp (j.analyticAt _)
  have db : HasFDerivAt b j 0 := by
    have ds' : HasFDerivAt s (ContinuousLinearMap.id ℂ E) (j 0) := by rwa [map_zero]
    exact ds'.comp 0 j.hasFDerivAt
  let g := fun z => P (f (b z) - f x)
  have ag : AnalyticAt ℂ g 0 := by
    have h := (show AnalyticAt ℂ f (b 0) by rwa [hb]).comp ab
    exact (P.analyticAt _).comp (h.sub analyticAt_const)
  have dg : HasFDerivAt g (P.comp (D.comp j)) 0 := by
    have h := (show HasFDerivAt f D (b 0) by rwa [hb]).comp 0 db
    exact P.hasFDerivAt.comp 0 (h.sub_const _)
  have mem : ∀ᶠ z in 𝓝 (0 : A), j z ∈ V ∧ b z ∈ U ∧
      (g z : F) = f (b z) - f x := by
    have tj : Tendsto j (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (j.continuous.continuousAt (x := 0)).tendsto
    have tb : Tendsto b (𝓝 0) (𝓝 x) := by
      simpa only [hb] using ab.continuousAt.tendsto
    filter_upwards [tj hV,tb hu,tj.eventually he] with z hz hzu hez
    have hm : f (b z) - f x ∈ B := by
      change R (f (b z) - f x) = 0
      rw [map_sub]
      exact hez.trans z.property
    exact ⟨hz,hzu,congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hT hm)⟩
  obtain ⟨W,hW,hW0⟩ := eventually_iff_exists_mem.mp mem
  have hg : InjOn g W := by
    intro z hz y hy e
    have eq := congrArg Subtype.val e
    rw [(hW0 z hz).2.2,(hW0 y hy).2.2] at eq
    exact Subtype.ext (hVi (hW0 z hz).1 (hW0 y hy).1
      (hi (hW0 z hz).2.1 (hW0 y hy).2.1 (sub_left_inj.mp eq)))
  have hinj := ih L R hL hR g ag W hW hg
  rw [dg.fderiv] at hinj
  intro z y e
  have hz : z - y ∈ A := by
    change R (D (z - y)) = 0
    rw [map_sub,show D z = D y from e,sub_self,map_zero]
  have hz' : (⟨z - y,hz⟩ : A) = 0 := by
    apply hinj
    rw [map_zero]
    change P (D (z - y)) = 0
    rw [map_sub,show D z = D y from e,sub_self,map_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val hz')

end RegularInjection
end ComplexFiberBundle.Analysis.ComplexAnalysis
end
