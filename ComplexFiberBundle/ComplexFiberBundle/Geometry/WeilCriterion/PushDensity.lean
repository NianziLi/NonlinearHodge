import ComplexFiberBundle.Geometry.WeilCriterion.EndDensityReduction


/-! Extension by zero of compactly supported matrix coefficients on
one chart. The two cotangent weights distinguish a primitive from
its Dolbeault derivative. -/
noncomputable section
open TopologicalSpace Topology Set Filter
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "E" => V →L[ℂ] V

private def transport (i j : ι) (s : S) : E →L[ℂ] E :=
  let c := ContinuousLinearMap.compL ℂ V V V
  (c (A.T i j s)).comp (c.flip (A.T j i s))

private def pushBy (α : ℂ → ℂ) (i : ι) (f : ℂ → E) (j : ι) (z : ℂ) : E := by
  classical
  let s := (e.chart j).symm z
  exact if z ∈ (e.chart j).target ∧ s ∈ O i then
    α (J j i s 1) • transport A i j s (f (e.chart i s)) else 0

/-- Push a density supported in a coordinate chart to the whole curve. -/
def push (i : ι) (f : ℂ → E) (j : ι) (z : ℂ) : E :=
  pushBy e A (fun c => c * star c) i f j z

/-- Push a canonical coefficient. Only the holomorphic Jacobian occurs. -/
def pushOne (i : ι) (f : ℂ → E) (j : ι) (z : ℂ) : E :=
  pushBy e A id i f j z

variable {s : S}

omit [FiniteDimensional ℂ V] in
private lemma by_chart (α : ℂ → ℂ) (i : ι) (f : ℂ → E) (j : ι)
    (hi : s ∈ O i) (hj : s ∈ O j) :
    pushBy e A α i f j (e.chart j s) =
      α (J j i s 1) • transport A i j s (f (e.chart i s)) := by
  rw [pushBy, if_pos (And.intro ((e.chart j).map_source (e.mem hj))
    (by rw [(e.chart j).left_inv (e.mem hj)]; exact hi)), (e.chart j).left_inv (e.mem hj)]

omit [FiniteDimensional ℂ V] in
theorem push_chart (i : ι) (f : ℂ → E) (j : ι) (hi : s ∈ O i) (hj : s ∈ O j) :
    push e A i f j (e.chart j s) = (J j i s 1 * star (J j i s 1)) •
      (A.T i j s).comp ((f (e.chart i s)).comp (A.T j i s)) :=
  by_chart e A (fun c => c * star c) i f j hi hj

omit [FiniteDimensional ℂ V] in
theorem pushOne_chart (i : ι) (f : ℂ → E) (j : ι) (hi : s ∈ O i) (hj : s ∈ O j) :
    pushOne e A i f j (e.chart j s) = J j i s 1 •
      (A.T i j s).comp ((f (e.chart i s)).comp (A.T j i s)) :=
  by_chart e A id i f j hi hj

include e in
private lemma jac_mul (i j k : ι) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    J j i s 1 = J j k s 1 * J k i s 1 := by
  have h1 := e.change j k s hj hk
  have h2 := e.change k i s hk hi
  have h3 := e.change j i s hj hi
  have hdj : DifferentiableAt ℂ (e.chart k ∘ (e.chart j).symm) (e.chart j s) :=
    e.in_chart hj ((e.hol k).mdifferentiableAt ((O k).isOpen.mem_nhds hk))
  have hdk : DifferentiableAt ℂ (e.chart i ∘ (e.chart k).symm) (e.chart k s) :=
    e.in_chart hk ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))
  have heq : (e.chart i ∘ (e.chart j).symm) =ᶠ[𝓝 (e.chart j s)]
      (e.chart i ∘ (e.chart k).symm) ∘ (e.chart k ∘ (e.chart j).symm) := by
    have hcont : ContinuousAt (e.chart j).symm (e.chart j s) :=
      (e.chart j).symm.continuousAt ((e.chart j).map_source (e.mem hj))
    filter_upwards [hcont.eventually_mem (by rw [(e.chart j).left_inv (e.mem hj)]; exact (O k).isOpen.mem_nhds hk)]
      with z hz
    simp only [Function.comp_apply, (e.chart k).left_inv (e.mem hz)]
  have hcomp := heq.fderiv_eq.trans (fderiv_comp (e.chart j s)
    (by simpa [(e.chart j).left_inv (e.mem hj)] using hdk) hdj)
  have happ := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hcomp
  rw [← h3] at happ
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, (e.chart j).left_inv (e.mem hj), ← h1, ← h2] at happ
  rw [happ]
  simpa only [smul_eq_mul, mul_one] using
    (J k i s).map_smul (J j k s 1) (1 : ℂ)

omit [FiniteDimensional ℂ V] in
private lemma by_overlap (α : ℂ → ℂ) (hα : ∀ x y, α (x*y) = α x * α y)
    (i : ι) (f : ℂ → E) (j k : ι) (hj : s ∈ O j) (hk : s ∈ O k) :
    pushBy e A α i f j (e.chart j s) =
      α (J j k s 1) • (A.T k j s).comp
        ((pushBy e A α i f k (e.chart k s)).comp (A.T j k s)) := by
  by_cases hi : s ∈ O i
  · rw [by_chart e A α i f j hi hj,by_chart e A α i f k hi hk,
      jac_mul e i j k hi hj hk,hα]
    ext v
    simp only [transport,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply,map_smul,
      A.cocycle i k j s hi hk hj, A.cocycle j k i s hj hk hi,smul_smul]
  · ext v
    rw [pushBy, pushBy, (e.chart j).left_inv (e.mem hj), (e.chart k).left_inv (e.mem hk),
      if_neg (fun h => hi h.2), if_neg (fun h => hi h.2)]
    simp

private def coord (i j : ι) : OpenPartialHomeomorph ℂ ℂ := (e.chart j).symm.trans (e.chart i)

private lemma coord_diff (i j : ι) : DifferentiableOn ℂ (coord e i j) (coord e i j).source := by
  intro z hz
  have hi : (e.chart j).symm z ∈ O i := by
    change _ ∈ (O i : Set S)
    rw [← e.source]
    exact hz.2
  have hj : (e.chart j).symm z ∈ O j := by
    change _ ∈ (O j : Set S)
    rw [← e.source]
    exact (e.chart j).map_target hz.1
  have h := e.in_chart hj ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))
  rw [(e.chart j).right_inv hz.1] at h
  exact h.differentiableWithinAt

private def gauge (i j : ι) (z : ℂ) : E →L[ℂ] E := transport A i j ((e.chart j).symm z)

omit [FiniteDimensional ℂ V] in
private lemma gauge_diff (i j : ι) : DifferentiableOn ℂ (gauge e A i j) (coord e i j).source := by
  intro z hz
  let x := (e.chart j).symm z
  have hi : x ∈ O i := by
    change _ ∈ (O i : Set S)
    rw [← e.source]
    exact hz.2
  have hj : x ∈ O j := by
    change _ ∈ (O j : Set S)
    rw [← e.source]
    exact (e.chart j).map_target hz.1
  have hx : e.chart j x = z := (e.chart j).right_inv hz.1
  have h (l m : ι) (hl : x ∈ O l) (hm : x ∈ O m) :
      DifferentiableAt ℂ (A.T l m ∘ (e.chart j).symm) z := by
    have h' := e.in_chart hj ((A.hol l m).mdifferentiableAt
      (((O l).isOpen.inter (O m).isOpen).mem_nhds (show x ∈ (O l ∩ O m : Set S) from ⟨hl,hm⟩)))
    rwa [hx] at h'
  let c := ContinuousLinearMap.compL ℂ V V V
  exact ((c.differentiableAt.comp z (h i j hi hj)).clm_comp
    (c.flip.differentiableAt.comp z (h j i hj hi))).differentiableWithinAt

omit [FiniteDimensional ℂ V] in
private lemma push_local (α : ℂ → ℂ) (i : ι) (f : ℂ → E) (j : ι)
    {z : ℂ} (hz : z ∈ (coord e i j).source) :
    pushBy e A α i f j =ᶠ[𝓝 z] fun w =>
      α (deriv (coord e i j) w) • gauge e A i j w (f (coord e i j w)) := by
  filter_upwards [(coord e i j).open_source.mem_nhds hz] with w hw
  have hi : (e.chart j).symm w ∈ O i := by
    change _ ∈ (O i : Set S)
    rw [← e.source]
    exact hw.2
  have hj : (e.chart j).symm w ∈ O j := by
    change _ ∈ (O j : Set S)
    rw [← e.source]
    exact (e.chart j).map_target hw.1
  have hd := e.change j i ((e.chart j).symm w) hj hi
  rw [(e.chart j).right_inv hw.1] at hd
  dsimp only [pushBy]
  rw [if_pos ⟨hw.1, hi⟩, hd, fderiv_apply_one_eq_deriv]
  rfl

variable [T2Space S]

omit [FiniteDimensional ℂ V] in
private lemma push_away (f : ℂ → E) (α : ℂ → ℂ) (i : ι)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target)
    (j : ι) {z : ℂ} (hz : z ∈ (e.chart j).target)
    (hi : (e.chart j).symm z ∉ O i) :
    pushBy e A α i f j =ᶠ[𝓝 z] fun _ => 0 := by
  let K := (e.chart i).symm '' tsupport f
  have hK : IsCompact K := hc.image_of_continuousOn ((e.chart i).symm.continuousOn.mono hs)
  have hx : (e.chart j).symm z ∈ Kᶜ := by
    rintro ⟨w,hw,he⟩
    apply hi
    change _ ∈ (O i : Set S)
    rw [← e.source,← he]
    exact (e.chart i).map_target (hs hw)
  filter_upwards [((e.chart j).continuousAt_symm hz).preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds hx)] with w hw
  unfold pushBy
  dsimp only
  split
  next h =>
      have h0 : f (e.chart i ((e.chart j).symm w)) = 0 := by
        by_contra hn
        exact hw ⟨_,subset_closure (show e.chart i ((e.chart j).symm w) ∈ Function.support f from hn),
          (e.chart i).left_inv (e.mem h.2)⟩
      rw [h0,map_zero,smul_zero]
  next _ => rfl

private lemma push_smooth (f : ℂ → E) (α : ℂ → ℂ) (hα : ContDiff ℝ ∞ α) (i : ι)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target)
    (j : ι) : ContDiffOn ℝ ∞ (pushBy e A α i f j) (e.chart j).target := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  intro z hz
  by_cases hi : (e.chart j).symm z ∈ O i
  · have hx : z ∈ (coord e i j).source := ⟨hz,e.mem hi⟩
    have h := (coord_diff e i j).analyticOnNhd (coord e i j).open_source z hx
    have ht : AnalyticAt ℂ (gauge e A i j) z := Complex.analyticAt_iff_eventually_differentiableAt.mpr ((coord e i j).open_source.eventually_mem hx |>.mono fun w hw => (gauge_diff e A i j).differentiableAt ((coord e i j).open_source.mem_nhds hw))
    have hu : ContDiffAt ℂ ∞ (coord e i j) z := h.contDiffAt
    have hv : ContDiffAt ℂ ∞ (gauge e A i j) z := ht.contDiffAt
    have hd : ContDiffAt ℂ ∞ (deriv (coord e i j)) z := h.deriv.contDiffAt
    have hev : ContDiff ℂ ∞ (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
      contDiff_fst.clm_apply contDiff_snd
    have hev' := (hev.restrict_scalars ℝ).contDiffAt.comp z ((hv.restrict_scalars ℝ).prodMk
      (hf.contDiffAt.comp z (hu.restrict_scalars ℝ)))
    exact (((hα.contDiffAt.comp z (hd.restrict_scalars ℝ)).smul
      hev').congr_of_eventuallyEq
        (push_local e A α i f j hx)).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq (push_away e A f α i hc hs j hz hi)).contDiffWithinAt

/-- At a point of overlap, differentiating a pushed primitive adds
precisely the conjugate Jacobian. No regularity is needed at other
points of the original coefficient. -/
theorem dbar_pushOne_at (f : ℂ → E) (i : ι) (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target)
    (j : ι) (z : ℂ) (hz : z ∈ (e.chart j).target)
    (hf : (e.chart j).symm z ∈ O i → DifferentiableAt ℝ f (e.chart i ((e.chart j).symm z))) :
    dbar (pushOne e A i f j) z 1 = push e A i (fun w => dbar f w 1) j z := by
  by_cases hi : (e.chart j).symm z ∈ O i
  · let g := coord e i j
    let U := gauge e A i j
    have hx : z ∈ g.source := ⟨hz,e.mem hi⟩
    have h := (coord_diff e i j).analyticOnNhd g.open_source z hx
    letI : CompleteSpace V := FiniteDimensional.complete ℂ V
    have hu : DifferentiableAt ℂ U z :=
      (gauge_diff e A i j).differentiableAt (g.open_source.mem_nhds hx)
    have ht : AnalyticAt ℂ U z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((g.open_source.eventually_mem hx).mono fun w hw =>
        (gauge_diff e A i j).differentiableAt (g.open_source.mem_nhds hw))
    have huR : DifferentiableAt ℝ U z := ((ht.contDiffAt (n := ∞)).restrict_scalars ℝ).differentiableAt (by simp)
    have hg : DifferentiableAt ℂ g z := h.differentiableAt
    have hS : DifferentiableAt ℂ (fun w => (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) (deriv g w)) z :=
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).differentiableAt.comp z h.deriv.differentiableAt
    have hf' : DifferentiableAt ℝ f (g z) := hf hi
    have hfg : DifferentiableAt ℝ (f ∘ g) z := hf'.comp z (hg.restrictScalars ℝ)
    have hev : ContDiff ℂ ∞ (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
      contDiff_fst.clm_apply contDiff_snd
    have hUfg : DifferentiableAt ℝ (fun w => U w ((f ∘ g) w)) z :=
      ((hev.restrict_scalars ℝ).differentiable (by simp) _).comp (f := fun w => (U w, (f ∘ g) w)) z
        (huR.prodMk hfg)
    have hp : pushOne e A i f j =ᶠ[𝓝 z]
        fun w => (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) (deriv g w) (U w ((f ∘ g) w)) :=
      push_local e A id i f j hx
    have hq : push e A i (fun w => dbar f w 1) j z =
        (deriv g z * star (deriv g z)) • U z (dbar f (g z) 1) :=
      (push_local e A (fun c => c * star c) i (fun w => dbar f w 1) j hx).eq_of_nhds
    have hd : dbar f (g z) (deriv g z) = star (deriv g z) • dbar f (g z) 1 := by
      have hw := antiPart_smul (fderiv ℝ f (g z)) (deriv g z) (1:ℂ)
      rw [smul_eq_mul,mul_one] at hw
      exact hw
    rw [hq, dbar_congr_germ hp, dbar_frame hS hUfg, dbar_frame hu hfg,
      dbar_comp_holomorphic hf' hg, fderiv_apply_one_eq_deriv, hd]
    simp [ContinuousLinearMap.lsmul_apply, map_smul, smul_smul, mul_comm]
  · have h0 : pushOne e A i f j =ᶠ[𝓝 z] fun _ => 0 :=
      push_away e A f id i hc hs j hz hi
    rw [dbar_congr_germ h0,dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
    simp [push,pushBy,hi]

theorem dbar_pushOne (f : ℂ → E) (i : ι) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target)
    (j : ι) (z : ℂ) (hz : z ∈ (e.chart j).target) :
    dbar (pushOne e A i f j) z 1 = push e A i (fun w => dbar f w 1) j z :=
  dbar_pushOne_at e A f i hc hs j z hz fun _ => hf.differentiable (by simp) _

theorem density_push (f : ℂ → E) (i : ι) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target) :
    Density e A (push e A i f) := by
  have hα : ContDiff ℝ ∞ (fun c : ℂ => c * star c) :=
    contDiff_id.mul Complex.conjCLE.contDiff
  refine ⟨push_smooth e A f _ hα i hf hc hs,?_⟩
  intro j k s hj hk
  exact by_overlap e A (fun c => c * star c)
    (fun x y => by simp only [star_mul]; ring) i f j k hj hk

theorem exact_push (f : ℂ → E) (i : ι) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (e.chart i).target) :
    ExactDensity e A (push e A i (fun z => dbar f z 1)) := by
  refine ⟨pushOne e A i f,push_smooth e A f id contDiff_id i hf hc hs,?_,
    dbar_pushOne e A f i hf hc hs⟩
  intro j k s hj hk
  exact by_overlap e A id (fun _ _ => rfl) i f j k hj hk

end ComplexFiberBundle.Cohomology.SerreDuality
end
