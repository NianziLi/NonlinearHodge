import ComplexFiberBundle.Geometry.HodgeVariation.NonlinearDiskDiscrepancy

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)
variable {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}
variable {T} [FiniteDimensional ℂ B] (hw : T.Trial W) (hr : T.Model R)
  {C : B →L[ℂ] ↥T.cocycles}
  (hc : ∀ b i j z, z ∈ T.K i j → T.get i j z (C b).val = variation R T b i j z)
  {L : Unknown ι B ≃L[ℂ] ↥T.cocycles} (hl : ∀ u, L u = T.delta u.1 - C u.2)

include hw hr hc hl
theorem defect_linear (u : Unknown ι B) :
    (vertical (T.defect W R) 0 0 u).val = (L u).val := by
  rw [hl u]
  funext p
  apply ContinuousMap.ext
  intro z
  have h := defect_derivative hw hr u p.1 p.2 z z.property
  rw [sample_eq,← T.formula u.1 _ _ z.property,← hc u.2 _ _ _ z.property,
    T.get_mem _ _ z.property,T.get_mem _ _ z.property,T.get_mem _ _ z.property] at h
  exact h

variable [FiniteDimensional ℂ A]

/-- Existence and local uniqueness of holomorphic matching charts over the
test parameter.  Each entry of the first component is the correction to
the identity on the corresponding closed disk. -/
theorem solve_trial :
    ∃ s : A → Unknown ι B, s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧
      (∀ᶠ t in 𝓝 0, T.Matches W R t (s t)) ∧
      ∀ᶠ q in 𝓝 (0 : Vars A ι B), T.Matches W R q.1 q.2 ↔ s q.1 = q.2 := by
  let D := vertical (T.defect W R) 0 0
  let K := T.leftAnalytic - D
  have hk : IsCompactOperator K := T.compact_remainder D (defect_coboundary hw hr)
  have he (u : Unknown ι B) (i j : ι) (z : ℂ) (hz : z ∈ Disk)
      (hs : z ∈ tsupport (T.sourcePiece i j).χ) :
      (T.sourcePiece i j).data z (D u + K u) = eval z (u.1 i) := by
    have eq : D u + K u = T.leftAnalytic u := by change D u + (T.leftAnalytic u - D u) = _; abel
    rw [eq]
    exact (T.sample_eq i j z _).trans (T.leftFormula u i j (T.contains i j hz hs))
  have hinj : Function.Injective D := by
    intro u v h
    apply L.injective
    apply Subtype.ext
    rw [← defect_linear hw hr hc hl u,← defect_linear hw hr hc hl v]
    exact congrArg Subtype.val h
  have hsur (v : ↥T.analyticRows)
      (hv : ∀ a : T.Triangle, (a.identityData hw hr).Closed v) : ∃ u, D u = v := by
    have hclosed := T.fill_edges v (fun a => a.central_jump hw hr v (hv a))
    obtain ⟨u,hu⟩ := L.surjective ⟨v.val,hclosed⟩
    refine ⟨u,Subtype.ext ?_⟩
    exact (defect_linear hw hr hc hl u).trans (congrArg Subtype.val hu)
  obtain ⟨s,hs,ha,hz,hu⟩ :=
    solve_overlap_c1 (w := (0:A)) (x := (0 : Unknown ι B)) (F := T.defect W R)
      (defect_c1 hw hr) (defect_zero hw hr) T.sourcePiece T.unity K hk he hinj
      (fun a : T.Triangle => a.identityData hw hr) hsur
  refine ⟨s,hs,ha,?_,?_⟩
  · have h : Tendsto (fun t => (t,s t)) (𝓝 0) (𝓝 (0 : Vars A ι B)) := by
      have ht := (continuousAt_id.prodMk ha.continuousAt).tendsto
      rw [hs] at ht
      exact ht
    filter_upwards [hz,h.eventually (defect_iff hw hr)] with t ht h'
    exact h'.mp ht
  · filter_upwards [hu,defect_iff hw hr] with q hq hq'
    exact hq'.symm.trans hq

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)

open DiskMotion
variable {s : A → Unknown ι B} {i : ι} {z : ℂ}

def liftChart (s : A → Unknown ι B) (i : ι) (q : A × ℂ) :=
  (q.1,corrected (s q.1) i q.2)

omit [Fintype ι] [NormedSpace ℂ A] [NormedSpace ℂ B] in
theorem liftChart_zero (hs : s 0 = 0) (i : ι) (z : ℂ) :
    liftChart s i (0,z) = (0,z) := by rw [liftChart,hs,center_corr]

variable [CompleteSpace B]

theorem liftChart_analytic (ha : AnalyticAt ℂ s 0) (i : ι) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (liftChart s i) (0,z) := by
  have he : AnalyticAt ℂ eval z :=
    DifferentiableOn.analyticAt (s := ball (0:ℂ) 1)
      (fun _ h => (eval_hol (mem_ball_zero_iff.mp h)).differentiableWithinAt)
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have hu : ContDiffAt ℂ ω (fun q : A × ℂ => (s q.1).1 i) (0,z) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => DiskAlgebra) i).contDiff.contDiffAt.comp _
      (contDiffAt_fst.comp _ (ha.contDiffAt.comp (f := Prod.fst) (0,z) contDiffAt_fst))
  have hv : ContDiffAt ℂ ω (fun q : A × ℂ => eval q.2) (0,z) :=
    he.contDiffAt.comp (f := Prod.snd) (0,z) contDiffAt_snd
  exact (contDiffAt_fst.prodMk (contDiffAt_snd.add (hv.clm_apply hu))).analyticAt

theorem liftChart_unit [FiniteDimensional ℂ A] (hs : s 0 = 0)
    (ha : AnalyticAt ℂ s 0) (i : ι) (hz : ‖z‖ < 1) :
    IsUnit (fderiv ℝ (liftChart s i) (0,z)) := by
  let L := fderiv ℂ (liftChart s i) (0,z)
  let I := ContinuousLinearMap.inr ℂ A ℂ
  let P := ContinuousLinearMap.fst ℂ A ℂ
  have hd := (liftChart_analytic ha i hz).differentiableAt
  have h1 : P.comp L = P :=
    (P.hasFDerivAt.comp (0,z) hd.hasFDerivAt).unique P.hasFDerivAt
  have hi : HasFDerivAt (liftChart s i) L (I z) := hd.hasFDerivAt
  have he : liftChart s i ∘ I = I := funext (liftChart_zero hs i)
  have hv := hi.comp z I.hasFDerivAt
  rw [he] at hv
  have h2 : L.comp I = I := hv.unique I.hasFDerivAt
  have h0 : Function.Injective L := by
    intro x y h
    have h3 : x.1 = y.1 := calc
      _ = P (L x) := (DFunLike.congr_fun h1 x).symm
      _ = P (L y) := congrArg P h
      _ = _ := DFunLike.congr_fun h1 y
    have h4 : x - y = I (x.2-y.2) := Prod.ext (sub_eq_zero.mpr h3) rfl
    have hx : L (x-y) = x-y := by rw [h4]; exact DFunLike.congr_fun h2 _
    apply sub_eq_zero.mp
    rw [← hx,map_sub,h,sub_self]
  have hb : Function.Bijective L :=
    ⟨h0,LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from h0)⟩
  rw [hd.fderiv_restrictScalars ℝ]
  exact (ContinuousLinearMap.isUnit_iff_bijective (f := L.restrictScalars ℝ)).mpr hb

/-- The solutions induce actual holomorphic coordinate changes on the
smaller disks, with jointly holomorphic local inverses. -/
theorem liftChart_embedding [FiniteDimensional ℂ A] (hs : s 0 = 0)
    (ha : AnalyticAt ℂ s 0) (i : ι) :
    ∃ U : Set A, IsOpen U ∧ 0 ∈ U ∧
      ∃ e : OpenPartialHomeomorph (A × ℂ) (A × ℂ),
        e.source = U ×ˢ ball (0:ℂ) (1/2) ∧ ⇑e = liftChart s i ∧
        ∀ q ∈ e.source, AnalyticAt ℂ e q ∧ AnalyticAt ℂ e.symm (e q) := by
  let K := closedBall (0:ℂ) (1/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hK : K ⊆ ball (0:ℂ) 1 := closedBall_subset_ball (by norm_num)
  let F := liftChart s i
  let Good := fun q => AnalyticAt ℂ F q ∧ IsUnit (fderiv ℝ F q)
  have hgood (z : ℂ) (hz : z ∈ K) : ∀ᶠ q in 𝓝 ((0:A),z), Good q := by
    have hz' := mem_ball_zero_iff.mp (hK hz)
    have h := liftChart_analytic ha i hz'
    have hd : ContDiffAt ℝ ∞ F (0,z) := h.contDiffAt.restrict_scalars ℝ
    have hc := hd.continuousAt_fderiv (by simp)
    exact h.eventually_analyticAt.and
      (hc.eventually (Units.isOpen.mem_nhds (liftChart_unit hs ha i hz')))
  obtain ⟨V,hV,hv,he⟩ := uniform_neighborhood hk hgood
  have hloc (q : A × ℂ) (hq : Good q) :
      ∃ e : OpenPartialHomeomorph (A × ℂ) (A × ℂ), q ∈ e.source ∧ F = e :=
    local_regular (hq.1.contDiffAt.restrict_scalars ℝ) hq.2
  have hl : IsLocalHomeomorphOn F ({0} ×ˢ K) := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change b = 0 at hb
    subst b
    exact hloc _ (he _ hv _ hz)
  obtain ⟨W,hW,hw,hi⟩ := uniform_injective (f := F) hk (fun _ => rfl) (liftChart_zero hs i) hl
  let S := (V ∩ W) ×ˢ ball (0:ℂ) (1/2)
  have hS : IsOpen S := (hV.inter hW).prod isOpen_ball
  have hreg (q : A × ℂ) (hq : q ∈ S) : Good q :=
    he q.1 hq.1.1 q.2 (ball_subset_closedBall hq.2)
  have hin : InjOn F S := by
    intro x hx y hy heq
    exact hi (show x ∈ W ×ˢ K from ⟨hx.1.2,ball_subset_closedBall hx.2⟩)
      (show y ∈ W ×ˢ K from ⟨hy.1.2,ball_subset_closedBall hy.2⟩) heq
  obtain ⟨e,hsc,hf⟩ := open_injective hS hin (fun q hq => hloc q (hreg q hq))
  refine ⟨V ∩ W,hV.inter hW,⟨hv,hw⟩,e,hsc,hf,?_⟩
  intro q hq
  have h := hreg q (hsc ▸ hq)
  have han : AnalyticAt ℂ e q := by rw [hf]; exact h.1
  exact ⟨han,analytic_inverse e hq han (by rw [hf];exact h.2)⟩

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)
variable {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}
variable {T}

/-- The auxiliary parameter is forced to be finite dimensional by the
augmented isomorphism and finite dimensionality of the disk cohomology. -/
theorem parameters_finite (L : Unknown ι B ≃L[ℂ] ↥T.cocycles)
    (hl : ∀ u i j z, z ∈ T.K i j →
      T.get i j z (L u).val = eval z (u.1 i) - T.g i j z * eval (T.w i j z) (u.1 j)
        - variation R T u.2 i j z) : FiniteDimensional ℂ B := by
  have hd (f : ι → DiskAlgebra) : L (f,0) = T.delta f := by
    apply Subtype.ext
    funext p
    apply ContinuousMap.ext
    intro z
    have hh := hl (f,0) p.1 p.2 z z.property
    have h0 : variation R T 0 p.1 p.2 z = 0 := map_zero _
    rw [← T.formula f _ _ z.property,h0,sub_zero,
      T.get_mem _ _ z.property,T.get_mem _ _ z.property] at hh
    exact hh
  let S := LinearMap.range T.delta.toLinearMap
  let ψ : B →ₗ[ℂ] T.H1 :=
    S.mkQ.comp (L.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℂ _ _))
  have hi : Function.Injective ψ := by
    intro b c h
    have hb : ψ (b-c) = 0 := by rw [map_sub,h,sub_self]
    have hv : L (0,b-c) ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hb
    obtain ⟨f,hf⟩ := hv
    have he : (f,(0:B)) = (0,b-c) := L.injective ((hd f).trans hf)
    exact sub_eq_zero.mp (congrArg Prod.snd he).symm
  let _ := T.finite_cohomology
  exact FiniteDimensional.of_injective ψ hi

variable [FiniteDimensional ℂ A]


/-- Match an arbitrary trial cocycle to a target whose augmented
infinitesimal map identifies the unknowns with the tangent cocycles.
The resulting local changes of coordinates are biholomorphic over
one common neighborhood of the trial parameter. -/
theorem solve_disk_system (hw : T.Trial W) (hr : T.Model R)
    (L : Unknown ι B ≃L[ℂ] ↥T.cocycles)
    (hl : ∀ u i j z, z ∈ T.K i j →
      T.get i j z (L u).val = eval z (u.1 i) - T.g i j z * eval (T.w i j z) (u.1 j)
        - variation R T u.2 i j z) :
    ∃ (s : A → Unknown ι B) (U : Set A), s 0 = 0 ∧ IsOpen U ∧ 0 ∈ U ∧
      AnalyticOnNhd ℂ s U ∧ (∀ t ∈ U, T.Matches W R t (s t)) ∧
      (∀ᶠ q in 𝓝 (0 : Vars A ι B), T.Matches W R q.1 q.2 ↔ s q.1 = q.2) ∧
      ∀ i : ι, ∃ e : OpenPartialHomeomorph (A × ℂ) (A × ℂ),
        U ×ˢ ball (0:ℂ) (1/2) ⊆ e.source ∧ ⇑e = liftChart s i ∧
        ∀ q ∈ e.source, AnalyticAt ℂ e q ∧ AnalyticAt ℂ e.symm (e q) := by
  let _ := parameters_finite L hl
  obtain ⟨C,hc⟩ := hr.variationMap
  have he (u : Unknown ι B) : L u = T.delta u.1 - C u.2 := by
    apply Subtype.ext
    funext p
    apply ContinuousMap.ext
    intro z
    have hh := hl u p.1 p.2 z z.property
    rw [← T.formula u.1 _ _ z.property,← hc u.2 _ _ _ z.property,
      T.get_mem _ _ z.property,T.get_mem _ _ z.property,T.get_mem _ _ z.property] at hh
    exact hh
  obtain ⟨s,hs,ha,hm,hu⟩ := solve_trial hw hr hc he
  choose V hV hv e hsrc hf hi using liftChart_embedding hs ha
  have ht : ∀ᶠ t in 𝓝 (0:A), ∀ i, t ∈ V i := eventually_all.mpr (fun i =>
    (hV i).mem_nhds (hv i))
  obtain ⟨U,hU,ho,h0⟩ := _root_.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (hm.and ht))
  refine ⟨s,U,hs,ho,h0,fun x hx => (hU x hx).1,fun x hx => (hU x hx).2.1,hu,fun i =>
    ⟨e i,?_,hf i,hi i⟩⟩
  rw [hsrc i]
  exact fun q hq => ⟨(hU q.1 hq.1).2.2 i,hq.2⟩

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
