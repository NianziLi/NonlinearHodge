import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleAdjointCovering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
An injective differential allows smoothness to be recovered from the
operator representation. We apply this in the identity chart and then
translate to prove smoothness of the subgroup inclusion everywhere.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

section RealCalculus
variable {V E A : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem splitInjection [FiniteDimensional ℝ A] (B : E →L[ℝ] A)
    (hi : Function.Injective B) : ∃ J : A →L[ℝ] E, ∀ x, J (B x) = x := by
  obtain ⟨J,hJ⟩ := LinearMap.exists_leftInverse_of_injective B.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨J.toContinuousLinearMap,?_⟩
  intro x
  change J (B.toLinearMap x) = x
  first | exact hJ x | exact LinearMap.congr_fun hJ x

/-- A local left inverse obtained after projecting onto the tangent image. -/
theorem smoothFromComposition [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    {T : E → A} {b : V → E} {u : V → A} {x : V} {B : E →L[ℝ] A}
    (hT : ContDiffAt ℝ ∞ T (b x)) (dT : HasFDerivAt T B (b x))
    (hi : Function.Injective B) (hb : ContinuousAt b x)
    (hu : ContDiffAt ℝ ∞ u x) (he : T ∘ b =ᶠ[𝓝 x] u) :
    ContDiffAt ℝ ∞ b x := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨J,hJ⟩ := splitInjection B hi
  let f : E → E := J ∘ T
  let D := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt f (D : E →L[ℝ] E) (b x) := by
    have de : J.comp B = (D : E →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      exact hJ
    rw [← de]
    exact J.hasFDerivAt.comp _ dT
  have hf : ContDiffAt ℝ ∞ f (b x) := J.contDiff.contDiffAt.comp _ hT
  have hs : HasStrictFDerivAt f (D : E →L[ℝ] E) (b x) := by
    apply hf.hasStrictFDerivAt hd <;> decide
  let e := hs.toOpenPartialHomeomorph f
  have hx : b x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hd' : HasFDerivAt e (D : E →L[ℝ] E) (e.symm (e (b x))) := by
    rw [e.left_inv hx]
    exact hd
  have hf' : ContDiffAt ℝ ∞ e (e.symm (e (b x))) := by
    rw [e.left_inv hx]
    exact hf
  have hsym : ContDiffAt ℝ ∞ e.symm (J (u x)) := by
    have h0 : J (u x) = e (b x) := congrArg J he.self_of_nhds.symm
    rw [h0]
    exact e.contDiffAt_symm (e.map_source hx) hd' hf'
  have hju : ContDiffAt ℝ ∞ (J ∘ u) x := J.contDiff.contDiffAt.comp x hu
  refine (hsym.comp x hju).congr_of_eventuallyEq ?_
  filter_upwards [hb.preimage_mem_nhds (e.open_source.mem_nhds hx),he] with y hy he'
  have eq : e (b y) = J (u y) := congrArg J he'
  simp only [Function.comp_apply,← eq,e.left_inv hy]

/-- A smooth local coordinate map with a smooth inverse germ has smooth
inverse on an open neighborhood of that germ. -/
theorem smoothInverseNear [FiniteDimensional ℝ A]
    (e : OpenPartialHomeomorph A A) {a : A} (ha : a ∈ e.target)
    (h : ContDiff ℝ ∞ e) (hs : ContDiffAt ℝ ∞ e.symm a) :
    ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ e.symm y := by
  have h1 : ContDiffAt ℝ 1 e.symm a := hs.of_le (by decide)
  have hn : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 1 e.symm y := by
    first | exact h1.eventually (by decide) | exact h1.eventually
  filter_upwards [hn,e.open_target.mem_nhds ha] with y hy hy'
  let B := fderiv ℝ e (e.symm y)
  let J := fderiv ℝ e.symm y
  have d : HasFDerivAt e B (e.symm y) :=
    (h.contDiffAt.differentiableAt (by decide)).hasFDerivAt
  have dj : HasFDerivAt e.symm J (e (e.symm y)) := by
    rw [e.right_inv hy']
    exact (hy.differentiableAt (by decide)).hasFDerivAt
  have dc : HasFDerivAt (id : A → A) (J.comp B) (e.symm y) := by
    refine (dj.comp _ d).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds (e.map_target hy')] with z hz
    simp only [Function.comp_apply,id_eq,e.left_inv hz]
  have left : Function.LeftInverse J B := by
    intro z
    exact congrArg (fun D : A →L[ℝ] A => D z)
      (dc.unique (hasFDerivAt_id (e.symm y)))
  refine smoothFromComposition (T := e) (b := e.symm) (u := id)
    h.contDiffAt d left.injective (e.symm.continuousAt hy') contDiffAt_id ?_
  filter_upwards [e.open_target.mem_nhds hy'] with z hz
  exact e.right_inv hz

end RealCalculus

section Inclusion
variable {E A V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G H : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G] [Group H] [TopologicalSpace H] [ChartedSpace V H]

/-- In identity coordinates the adjoint representation is the partial
Fréchet derivative of the smooth two-variable conjugation map. -/
theorem smoothAdjointChart (F : G → (E →L[ℂ] E))
    (hF : ∀ g, F g = mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y => MulAut.conj g y) 1) :
    ContDiffAt ℂ ∞ (F ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1) := by
  let c := chartAt E (1 : G)
  let C : E → E → E := fun x y => c (MulAut.conj (c.symm x) (c.symm y))
  have hone (g : G) : MulAut.conj g 1 = 1 := map_one (MulAut.conj g)
  have joint : ContDiffAt ℂ ∞ (Function.uncurry C) (c 1,c 1) := by
    have a : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
        (fun p : G × G => p.1) := contMDiff_fst
    have b : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
        (fun p : G × G => p.2) := contMDiff_snd
    have h : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
        (fun p : G × G => MulAut.conj p.1 p.2) := by
      simp only [MulAut.conj_apply]
      exact (a.mul b).mul a.inv
    have h0 := h ((1 : G),(1 : G))
    rw [contMDiffAt_iff] at h0
    have d := h0.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨⟨z.1,z.2⟩,rfl⟩)
    change ContDiffAt ℂ ∞
      (fun z : E × E => chartAt E (MulAut.conj (1 : G) 1)
        (MulAut.conj (c.symm z.1) (c.symm z.2))) (c 1,c 1) at d
    rw [hone] at d
    exact d
  have law : F ∘ c.symm = fun x : E => fderiv ℂ (C x) (c 1) := by
    funext x
    let g := c.symm x
    have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => g) := contMDiff_const
    have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => y) := contMDiff_id
    have hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => MulAut.conj g y) := by
      simp only [MulAut.conj_apply]
      exact (a.mul b).mul a.inv
    have dh : HasFDerivAt (fun z : E => chartAt E (MulAut.conj g 1)
        (MulAut.conj g (c.symm z))) (F g) (c 1) := by
      rw [hF g]
      have h := ((hg 1).mdifferentiableAt (by decide)).hasMFDerivAt
      exact h.2.hasFDerivAt (by
        refine Filter.mem_of_superset Filter.univ_mem ?_
        intro z _
        exact ⟨z,rfl⟩)
    rw [hone] at dh
    exact dh.fderiv.symm
  change ContDiffAt ℂ ∞ (F ∘ c.symm) (c 1)
  rw [law]
  refine ContDiffAt.fderiv (f := C) (g := fun _ : E => c 1) joint ?_ ?_
  · exact contDiffAt_const
  · decide

/-- Recover the differential of a subgroup map in identity charts. -/
theorem smoothSubgroupInclusion (F : G → A)
    (hT : ContDiffAt ℂ ∞ (F ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1))
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,A) F) (B : E →L[ℂ] A)
    (hd : mfderiv 𝓘(ℂ,E) 𝓘(ℂ,A) F 1 = B) (hi : Function.Injective B)
    (j : H →* G) (hj : Continuous j) (d : V →L[ℝ] E)
    (u : V → A) (hu : ContDiff ℝ ∞ u)
    (du : HasFDerivAt u ((B.restrictScalars ℝ).comp d) 0)
    (hzero : ∀ a : H, chartAt V a a = 0)
    (htrans : ∀ (a : H) z, (chartAt V a).symm z = a * (chartAt V (1 : H)).symm z)
    (he : ∀ᶠ z in 𝓝 (0 : V), F (j ((chartAt V (1 : H)).symm z)) = u z) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ j ∧
      ∀ x : V, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) j 1 x = d x := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  let c := chartAt E (1 : G)
  let w := chartAt V (1 : H)
  let b : V → E := fun z => c (j (w.symm z))
  have hw : w 1 = 0 := hzero 1
  have hw0 : (0 : V) ∈ w.target := by
    rw [← hw]
    exact w.map_source (mem_chart_source V _)
  have w0 : w.symm 0 = 1 := by rw [← hw,w.left_inv (mem_chart_source V _)]
  have j0 : j (w.symm 0) = 1 := by rw [w0,map_one]
  have b0 : b 0 = c 1 := congrArg c j0
  have cj : ContinuousAt (fun z => j (w.symm z)) 0 :=
    hj.continuousAt.comp (w.symm.continuousAt hw0)
  have hsrc : j (w.symm 0) ∈ c.source := by rw [j0]; exact mem_chart_source E _
  have cb : ContinuousAt b 0 :=
    (c.continuousAt hsrc).comp (f := fun z : V => j (w.symm z)) cj
  have near : ∀ᶠ z in 𝓝 (0 : V), j (w.symm z) ∈ c.source :=
    cj.preimage_mem_nhds (c.open_source.mem_nhds hsrc)
  let T := F ∘ c.symm
  have eq : T ∘ b =ᶠ[𝓝 (0 : V)] u := by
    filter_upwards [near,he] with z hz hz'
    change F (c.symm (c (j (w.symm z)))) = u z
    rw [c.left_inv hz]
    exact hz'
  have dT : HasFDerivAt T B (c 1) := by
    have h := (hf 1).hasMFDerivAt
    rw [hd] at h
    exact h.2.hasFDerivAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro w _
      exact ⟨w,rfl⟩)
  have ct : ContDiffAt ℝ ∞ T (b 0) := by
    rw [b0]
    exact hT.restrict_scalars ℝ
  have dt : HasFDerivAt T (B.restrictScalars ℝ) (b 0) := by
    rw [b0]
    exact dT.restrictScalars ℝ
  have sb := smoothFromComposition ct dt hi cb hu.contDiffAt eq
  have db : HasFDerivAt b d 0 := by
    have db' := (sb.differentiableAt (by decide)).hasFDerivAt
    have dc : HasFDerivAt u ((B.restrictScalars ℝ).comp (fderiv ℝ b 0)) 0 :=
      (dt.comp 0 db').congr_of_eventuallyEq eq.symm
    have e : fderiv ℝ b 0 = d := by
      apply ContinuousLinearMap.ext
      intro x
      apply hi
      exact congrArg (fun D : V →L[ℝ] A => D x) (dc.unique du)
    rw [← e]
    exact db'
  constructor
  · intro a
    have ca : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => j a) := contMDiff_const
    have tr : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => j a * y) :=
      ca.mul contMDiff_id
    have ht := tr 1
    rw [contMDiffAt_iff] at ht
    have htr := ht.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z,rfl⟩)
    change ContDiffAt ℂ ∞ (fun z => chartAt E (j a * 1) (j a * c.symm z)) (c 1) at htr
    rw [mul_one] at htr
    have hr : ContDiffAt ℝ ∞ (fun z => chartAt E (j a) (j a * c.symm z)) (b 0) := by
      rw [b0]
      exact htr.restrict_scalars ℝ
    rw [contMDiffAt_iff]
    refine ⟨hj.continuousAt,?_⟩
    change ContDiffWithinAt ℝ ∞ (fun z : V => chartAt E (j a) (j ((chartAt V a).symm z)))
      _ (chartAt V a a)
    rw [hzero a]
    apply ContDiffAt.contDiffWithinAt
    refine (hr.comp 0 sb).congr_of_eventuallyEq ?_
    filter_upwards [near] with z hz
    change chartAt E (j a) (j ((chartAt V a).symm z)) =
      chartAt E (j a) (j a * c.symm (c (j (w.symm z))))
    rw [htrans,map_mul,c.left_inv hz]
  · have dm : HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,E) j 1 d := by
      refine ⟨hj.continuousAt,?_⟩
      change HasFDerivWithinAt (fun z : V => chartAt E (j 1) (j (w.symm z))) d _ (w 1)
      rw [map_one,hw]
      exact db.hasFDerivWithinAt
    intro x
    exact congrArg (fun D : V →L[ℝ] E => D x) dm.mfderiv

end Inclusion
end ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
end