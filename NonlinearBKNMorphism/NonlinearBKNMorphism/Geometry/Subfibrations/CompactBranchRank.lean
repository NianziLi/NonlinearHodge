import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchCoordinates

/-!
# The Jacobian is a nonzero germ

At a point of maximum rank complete the differential by a fixed
projection onto its kernel. In the resulting coordinates the map
is constant along small segments in the kernel. Isolated fibers
therefore force the rank to be full somewhere in every open set.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

set_option maxHeartbeats 1200000

private theorem pseudo_inverse (A : D →L[ℂ] D) :
    ∃ L : D →L[ℂ] D, ∀ v, A (L (A v)) = A v := by
  let R := LinearMap.range A.toLinearMap
  obtain ⟨s,hs⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,w,rfl⟩; exact ⟨w,rfl⟩))
  obtain ⟨q,hq⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  refine ⟨(s.comp q).toContinuousLinearMap,?_⟩
  intro v
  let w := A.toLinearMap.rangeRestrict v
  have h : q (A v) = w := DFunLike.congr_fun hq w
  change A (s (q (A v))) = A v
  rw [h]
  exact congrArg Subtype.val (DFunLike.congr_fun hs w)

private theorem kernel_surj (A B C : D →L[ℂ] D) (hi : Function.Injective B)
    (hd : Module.finrank ℂ (LinearMap.ker A.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.ker C.toLinearMap))
    (hh : ∀ v, C v = 0 → A (B v) = 0) {v : D} (hv : A v = 0) :
    ∃ w, C w = 0 ∧ B w = v := by
  let e := LinearEquiv.ofBijective B.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let K := LinearMap.ker A.toLinearMap
  let T := LinearMap.ker C.toLinearMap
  have h : T.map e.toLinearMap ≤ K := by
    rintro _ ⟨w,hw,rfl⟩
    exact hh w hw
  have he : T.map e.toLinearMap = K := Submodule.eq_of_le_of_finrank_le h (by
    rw [LinearEquiv.finrank_map_eq]; exact hd)
  exact show v ∈ T.map e.toLinearMap from he.symm ▸ (show v ∈ K from hv)

theorem regular_somewhere {f : D → D} {U : Set D} (ho : IsOpen U) (hu : U.Nonempty)
    (hf : AnalyticOnNhd ℂ f U)
    (hi : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    ∃ x ∈ U, jac f x ≠ 0 := by
  classical
  let _ := FiniteDimensional.completeSpace ℂ D
  let n (x : D) := Module.finrank ℂ (LinearMap.ker (fderiv ℂ f x).toLinearMap)
  have hm : ∃ m : ℕ, ∃ x ∈ U, n x = m := ⟨_,hu.choose,hu.choose_spec,rfl⟩
  obtain ⟨x,hx,hx'⟩ := Nat.find_spec hm
  have hmin (z : D) (hz : z ∈ U) : n x ≤ n z := hx' ▸ Nat.find_min' hm ⟨z,hz,rfl⟩
  refine ⟨x,hx,?_⟩
  intro he
  let A := fderiv ℂ f x
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
  obtain ⟨L,hL⟩ := pseudo_inverse A
  let F := fun z => z + L (f z - A z)
  have d (z : D) (hz : z ∈ U) :
      HasFDerivAt F (ContinuousLinearMap.id ℂ D + L.comp (fderiv ℂ f z - A)) z :=
    (hasFDerivAt_id _).add (L.hasFDerivAt.comp z
      ((hf z hz).differentiableAt.hasFDerivAt.sub A.hasFDerivAt))
  have d₀ : HasFDerivAt F (ContinuousLinearEquiv.refl ℂ D).toContinuousLinearMap x := by
    change HasFDerivAt F (ContinuousLinearMap.id ℂ D) x
    simpa only [show fderiv ℂ f x = A from rfl,sub_self,ContinuousLinearMap.comp_zero,add_zero]
      using d x hx
  have hF : ContDiffAt ℂ 1 F x := contDiffAt_id.add
    (L.contDiff.contDiffAt.comp x ((hf x hx).contDiffAt.sub A.contDiff.contDiffAt))
  let k := hF.toOpenPartialHomeomorph F d₀ one_ne_zero
  have hk : x ∈ k.source := hF.mem_toOpenPartialHomeomorph_source d₀ one_ne_zero
  have h₀ : k.symm (F x) = x := k.left_inv hk
  have h₁ : ContDiffAt ℂ 1 k.symm (F x) := hF.to_localInverse d₀ one_ne_zero
  have h₂ : ∀ᶠ y in 𝓝 (F x), DifferentiableAt ℂ (f ∘ k.symm) y ∧
      fderiv ℂ (f ∘ k.symm) y v = 0 := by
    filter_upwards [k.open_target.mem_nhds (k.map_source hk),h₁.eventually (by simp),
      h₁.continuousAt.eventually (ho.eventually_mem (h₀.symm ▸ hx))] with y hy hdy hy'
    let z := k.symm y
    let B := ContinuousLinearMap.id ℂ D + L.comp (fderiv ℂ f z - A)
    let C := fderiv ℂ k.symm y
    have hd : (F ∘ k.symm) =ᶠ[𝓝 y] id := k.open_target.eventually_mem hy |>.mono
      fun w hw => k.right_inv hw
    have hb : B.comp C = ContinuousLinearMap.id ℂ D :=
      ((d z hy').comp y hdy.differentiableAt_one.hasFDerivAt).unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq hd)
    have hs : Function.Surjective B := fun w => ⟨C w,DFunLike.congr_fun hb w⟩
    have hi' : Function.Injective B := LinearMap.injective_iff_surjective.mpr
      (show Function.Surjective B.toLinearMap from hs)
    have he (w : D) (hw : fderiv ℂ f z w = 0) : A (B w) = 0 := by
      change A (w + L (fderiv ℂ f z w - A w)) = 0
      rw [hw,zero_sub,map_neg,map_add,map_neg,hL,add_neg_cancel]
    obtain ⟨w,hw,hw'⟩ := kernel_surj A B (fderiv ℂ f z) hi' (hmin _ hy') he hv
    have he' : C v = w := hi' ((show B (C v) = v from DFunLike.congr_fun hb v).trans hw'.symm)
    have H := (hf z hy').differentiableAt.hasFDerivAt.comp y hdy.differentiableAt_one.hasFDerivAt
    refine ⟨H.differentiableAt,?_⟩
    rw [H.fderiv]
    change fderiv ℂ f z (C v) = 0
    rwa [he']
  let b := fun t : ℂ => F x + t • v
  have h₃ : b 0 = F x := by simp [b]
  have db (t : ℂ) : HasDerivAt b v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (F x)
  have tb : Tendsto b (𝓝 0) (𝓝 (F x)) := h₃ ▸ (db 0).continuousAt
  have t₀ : Tendsto (k.symm ∘ b) (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using h₁.continuousAt.tendsto.comp tb
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (tb.eventually h₂)
  have h₄ (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) r) :
      HasDerivAt ((f ∘ k.symm) ∘ b) 0 t := by
    have H := ((h ht).1.hasFDerivAt.comp_hasDerivAt t (db t))
    rwa [(h ht).2] at H
  have h₅ : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ Metric.ball (0:ℂ) r ∧
      b t ∈ k.target ∧ (f (k.symm (b t)) = f x → k.symm (b t) = x) ∧ t ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hr), (tb.eventually (k.open_target.eventually_mem (k.map_source hk))).filter_mono
      nhdsWithin_le_nhds, (t₀.eventually (hi x hx)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ha hb hn using ⟨ht,ha,hb,hn⟩
  obtain ⟨t,ht,ha,hb,hn⟩ := h₅.exists
  have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) r).isPreconnected
    (fun z hz => (h₄ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h₄ z hz).deriv) ht (Metric.mem_ball_self hr)
  simp only [Function.comp_apply,h₃,h₀] at H
  have e : b t = F x := (k.right_inv ha).symm.trans (congrArg k (hb H))
  exact (smul_eq_zero.mp (show t • v = 0 from add_eq_left.mp e)).elim hn hv'

end NonlinearBKNMorphism.Subfibrations.CompactBranch
