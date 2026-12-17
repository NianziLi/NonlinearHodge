import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
Li–Sheng, arXiv:2602.13838v3, §4, Corollary 4.27,
cor:assoc_rel_kahler_fiberwise_holo, source line 1800.

We use the principal atlas, reduction, Hamiltonian fiber and associated
quotient of Lemma 4.26. Its IsUnitary is equality of the restricted
principal connection forms. Its IsInduced is the pullback identity
q_K^*ω = pr_Y^*ω_Y − d⟨μ,A_K⟩ on all pairs of product tangent vectors.

The installed Lemma 2.30 uses a different presentation of the principal
bundle. We prove its pure-connection argument on the actual quotient
of Lemma 4.26. The fiber parameterizations are proved bijective, with
locally holomorphic inverse coordinates. Relative holomorphicity is
tested on arbitrary holomorphic parameterizations inside the fibers.

We also exhibit the global orthogonal splitting and prove its pointwise
characterization independently of any choice of adapted charts. The
last conjunct uses connection_coincidence for the native lift of the
paper's adapted-chart construction.
-/

namespace NzLean.RelativelyKahlerFibrations.Corollary427

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (nativeComplexHorizontalLift)
open NzLean.RelativelyKahlerFibrations.Lemma426

section Calculus

variable {U V E : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem leftAxis (s : U) (t : V) :
    HasFDerivAt (fun a : U => (a,t)) (ContinuousLinearMap.inl ℝ U V) s := by
  have hc : HasFDerivAt (fun _ : U => t) (0 : U →L[ℝ] V) s := by
    apply hasFDerivAt_const
  exact (ContinuousLinearMap.id ℝ U).hasFDerivAt.prodMk hc

private theorem rightAxis (s : U) (t : V) :
    HasFDerivAt (fun b : V => (s,b)) (ContinuousLinearMap.inr ℝ U V) t := by
  have hc : HasFDerivAt (fun _ : V => s) (0 : V →L[ℝ] U) t := by
    apply hasFDerivAt_const
  exact hc.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt

private theorem complex_of_real {g : V → E} {x : V} {D : V →L[ℝ] E}
    (hd : HasFDerivAt g D x)
    (hi : ∀ v : V, D (Complex.I • v) = Complex.I • D v) :
    DifferentiableAt ℂ g x := by
  have rv (r : ℝ) (v : V) : (r : ℂ) • v = r • v := by
    change (algebraMap ℝ ℂ r) • v = r • v
    apply IsScalarTower.algebraMap_smul
  have re (r : ℝ) (e : E) : (r : ℂ) • e = r • e := by
    change (algebraMap ℝ ℂ r) • e = r • e
    apply IsScalarTower.algebraMap_smul
  let L : V →L[ℂ] E :=
    { toFun := fun v => D v
      map_add' := fun v w => D.map_add v w
      map_smul' := by
        intro a v
        change D (a • v) = a • D v
        rw [← Complex.re_add_im a]
        simp only [add_smul, mul_smul, rv, re, map_add, map_smul, hi]
      cont := D.continuous }
  have hL : HasFDerivAt g L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
    exact hd
  exact hL.differentiableAt

private theorem differentiable_near {F : U × V → E} {z : U × V}
    (h : ContDiffAt ℝ ∞ F z) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F w := by
  have h₁ : ContDiffAt ℝ 1 F z := h.of_le (by simp)
  filter_upwards [h₁.eventually (by simp)] with w hw
  exact hw.differentiableAt (by simp)

/-- Differentiate the vertical Cauchy–Riemann equations in the
parameter direction and commute the two real derivatives. -/
private theorem parameter_derivative {F : U × V → E} {s : U} {t : V}
    (h : ContDiffAt ℝ ∞ F (s,t))
    (hv : ∀ᶠ z in 𝓝 (s,t), DifferentiableAt ℂ (fun w => F (z.1,w)) z.2)
    (u : U) :
    DifferentiableAt ℂ (fun w => fderiv ℝ F (s,w) (u,0)) t := by
  let H := fderiv ℝ (fderiv ℝ F) (s,t)
  let ev (d : U × V) : ((U × V) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E d
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) (s,t) :=
    h.fderiv_right (by simp)
  have hD : HasFDerivAt (fderiv ℝ F) H (s,t) :=
    (h₁.differentiableAt (by simp)).hasFDerivAt
  have he (d : U × V) : HasFDerivAt (fun z => fderiv ℝ F z d)
      ((ev d).comp H) (s,t) :=
    (ev d).hasFDerivAt.comp (s,t) hD
  have hp := (he (u,0)).comp t (rightAxis s t)
  apply complex_of_real hp
  intro v
  have hcr : (fun z => fderiv ℝ F z (0,Complex.I • v)) =ᶠ[𝓝 (s,t)]
      (fun z => Complex.I • fderiv ℝ F z (0,v)) := by
    filter_upwards [differentiable_near h,hv] with z hz hhol
    have hs : HasFDerivAt (fun w => F (z.1,w))
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ U V)) z.2 :=
      hz.hasFDerivAt.comp z.2 (rightAxis z.1 z.2)
    have hd := hs.unique (hhol.hasFDerivAt.restrictScalars ℝ)
    change ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ U V))
        (Complex.I • v) =
      Complex.I • ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ U V)) v
    rw [hd]
    exact map_smul (fderiv ℂ (fun w => F (z.1,w)) z.2) Complex.I v
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hj : HasFDerivAt (fun z => Complex.I • fderiv ℝ F z (0,v))
      (J.comp ((ev (0,v)).comp H)) (s,t) :=
    J.hasFDerivAt.comp (s,t) (he (0,v))
  have hm : H (u,0) (0,Complex.I • v) = Complex.I • H (u,0) (0,v) :=
    congrArg (fun L : (U × V) →L[ℝ] E => L (u,0))
      ((he (0,Complex.I • v)).unique (hj.congr_of_eventuallyEq hcr))
  have hsym := h.isSymmSndFDerivAt (by simp)
  change H (0,Complex.I • v) (u,0) = Complex.I • H (0,v) (u,0)
  exact (hsym (0,Complex.I • v) (u,0)).trans
    (hm.trans (congrArg (fun e : E => Complex.I • e) (hsym (u,0) (0,v))))

end Calculus

section Charts

private theorem readDerivative {𝕜 U E P : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace P] [ChartedSpace U P]
    {g : P → E} {p : P} {L : U →L[𝕜] E}
    (hg : HasMFDerivAt 𝓘(𝕜,U) 𝓘(𝕜,E) g p L) :
    HasFDerivAt (fun z : U => g ((chartAt U p).symm z)) L (chartAt U p p) := by
  have hw : HasFDerivWithinAt (fun z : U => g ((chartAt U p).symm z)) L
      (Set.range (𝓘(𝕜,U))) (chartAt U p p) := hg.2
  have hr : Set.range (𝓘(𝕜,U)) = Set.univ :=
    Set.range_eq_univ.mpr (fun z => ⟨z,rfl⟩)
  rw [hr, hasFDerivWithinAt_univ] at hw
  exact hw

variable {U V E P Y X : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace P] [ChartedSpace U P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace E X]

private theorem fiberMap {q : P × Y → X}
    (hq : MDifferentiable ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q)
    (p : P) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) (fun y => q (p,y)) := by
  intro y
  have hp : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,U) (fun _ : Y => p) y := by
    apply mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (id : Y → Y) y := by
    apply mdifferentiableAt_id
  exact (hq (p,y)).comp y
    (hp.hasMFDerivAt.prodMk hi.hasMFDerivAt).mdifferentiableAt

/-- Express the parameter derivative in one fixed target chart as the
point in the fiber varies. -/
private theorem parameterInChart
    [IsManifold 𝓘(ℂ,V) 1 Y] [IsManifold 𝓘(ℂ,E) 1 X]
    {q : P × Y → X}
    (hq : MDifferentiable ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q)
    (hs : ContMDiff ((𝓘(ℝ,U)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞ q)
    (p : P) (y : Y) (u : U) :
    DifferentiableAt ℂ
      (fun z : V =>
        let y' := (chartAt V y).symm z
        tangentD ℂ E E (chartAt E (q (p,y))) (q (p,y'))
          (tangentD ℝ U E (fun r : P => q (r,y')) p u))
      (chartAt V y y) := by
  let a := chartAt U p
  let b := chartAt V y
  let c := chartAt E (q (p,y))
  let s := a p
  let t := b y
  let F : U × V → E := fun z => c (q (a.symm z.1,b.symm z.2))
  have hF : ContDiffAt ℝ ∞ F (s,t) := by
    have hw : ContDiffWithinAt ℝ ∞ F
        (Set.range ((𝓘(ℝ,U)).prod (𝓘(ℝ,V)))) (s,t) :=
      (contMDiffAt_iff.mp (hs (p,y))).2
    have hr : Set.range ((𝓘(ℝ,U)).prod (𝓘(ℝ,V))) = Set.univ :=
      Set.range_eq_univ.mpr (fun z => ⟨z,rfl⟩)
    rw [hr, contDiffWithinAt_univ] at hw
    exact hw
  have hap : p ∈ a.source := mem_chart_source U p
  have hby : y ∈ b.source := mem_chart_source V y
  have ha : a.symm s = p := a.left_inv hap
  have hb : b.symm t = y := b.left_inv hby
  have hfst : ContinuousAt (Prod.fst : U × V → U) (s,t) :=
    continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : U × V → V) (s,t) :=
    continuous_snd.continuousAt
  have h₁ : ContinuousAt (fun z : U × V => a.symm z.1) (s,t) := by
    have houter : Tendsto a.symm (𝓝 s) (𝓝 (a.symm s)) :=
      a.symm.continuousAt (a.map_source hap)
    exact houter.comp hfst
  have h₂ : ContinuousAt (fun z : U × V => b.symm z.2) (s,t) := by
    have houter : Tendsto b.symm (𝓝 t) (𝓝 (b.symm t)) :=
      b.symm.continuousAt (b.map_source hby)
    exact houter.comp hsnd
  have hcont : ContinuousAt (fun z : U × V => q (a.symm z.1,b.symm z.2)) (s,t) := by
    have houter : Tendsto q (𝓝 (a.symm s,b.symm t))
        (𝓝 (q (a.symm s,b.symm t))) :=
      (hq (a.symm s,b.symm t)).continuousAt
    exact houter.comp (h₁.prodMk h₂)
  have hx₀ : q (a.symm s,b.symm t) ∈ c.source := by
    rw [ha,hb]
    exact mem_chart_source E (q (p,y))
  have nb : ∀ᶠ z : U × V in 𝓝 (s,t), z.2 ∈ b.target :=
    hsnd (b.open_target.mem_nhds (b.map_source hby))
  have nc : ∀ᶠ z : U × V in 𝓝 (s,t),
      q (a.symm z.1,b.symm z.2) ∈ c.source :=
    hcont (c.open_source.mem_nhds hx₀)
  have hchart (x : X) (hx : x ∈ c.source) :
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c x := by
    exact mdifferentiableAt_atlas (I := 𝓘(ℂ,E)) (e := c)
      (by apply chart_mem_atlas) hx
  have hv : ∀ᶠ z in 𝓝 (s,t),
      DifferentiableAt ℂ (fun w => F (z.1,w)) z.2 := by
    filter_upwards [nb,nc] with z hz hx
    have hinv : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) b.symm z.2 := by
      exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,V)) (e := b)
        (by apply chart_mem_atlas) hz
    have hm := (hchart _ hx).comp z.2
      ((fiberMap hq (a.symm z.1) (b.symm z.2)).comp z.2 hinv)
    exact (readDerivative hm.hasMFDerivAt).differentiableAt
  have hline : Tendsto (fun w : V => (s,w)) (𝓝 t) (𝓝 (s,t)) :=
    (show Continuous (fun w : V => (s,w)) from
      continuous_const.prodMk continuous_id).continuousAt
  apply (parameter_derivative hF hv u).congr_of_eventuallyEq
  filter_upwards [hline.eventually nc,hline.eventually (differentiable_near hF)]
    with w hw hd
  change q (a.symm s,b.symm w) ∈ c.source at hw
  change DifferentiableAt ℝ F (s,w) at hd
  rw [ha] at hw
  have hc := hchart _ hw
  have hcR : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (q (p,b.symm w))
      ((tangentD ℂ E E c (q (p,b.symm w))).restrictScalars ℝ) :=
    ⟨hc.continuousAt,
      ((readDerivative hc.hasMFDerivAt).restrictScalars ℝ).hasFDerivWithinAt⟩
  have hslice : MDifferentiableAt 𝓘(ℝ,U) 𝓘(ℝ,E)
      (fun r : P => q (r,b.symm w)) p := by
    have hi : MDifferentiableAt 𝓘(ℝ,U) 𝓘(ℝ,U) (id : P → P) p := by
      apply mdifferentiableAt_id
    have hk : MDifferentiableAt 𝓘(ℝ,U) 𝓘(ℝ,V) (fun _ : P => b.symm w) p := by
      apply mdifferentiableAt_const
    exact ((hs (p,b.symm w)).mdifferentiableAt (by simp)).comp p
      (hi.hasMFDerivAt.prodMk hk.hasMFDerivAt).mdifferentiableAt
  have hL := readDerivative (hcR.comp p hslice.hasMFDerivAt)
  have hR := hd.hasFDerivAt.comp s (leftAxis s w)
  exact congrArg (fun L : U →L[ℝ] E => L u) (hL.unique hR)

end Charts

section Differentials

private theorem coordinateD {𝕜 U V P Y : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [TopologicalSpace P] [ChartedSpace U P]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {g : P → Y} {p : P} {L : U →L[𝕜] V}
    (h : HasMFDerivAt 𝓘(𝕜,U) 𝓘(𝕜,V) g p L) :
    HasFDerivAt (fun z : U => chartAt V (g p) (g ((chartAt U p).symm z)))
      L (chartAt U p p) := by
  have hw : HasFDerivWithinAt
      (fun z : U => chartAt V (g p) (g ((chartAt U p).symm z)))
      L (Set.range (𝓘(𝕜,U))) (chartAt U p p) := h.2
  have hr : Set.range (𝓘(𝕜,U)) = Set.univ :=
    Set.range_eq_univ.mpr (fun z => ⟨z,rfl⟩)
  rw [hr,hasFDerivWithinAt_univ] at hw
  exact hw

private theorem coordinatePairD {𝕜 U V E P Y X : Type}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace P] [ChartedSpace U P]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [ChartedSpace E X]
    {q : P × Y → X} {p : P} {y : Y} {L : (U × V) →L[𝕜] E}
    (h : HasMFDerivAt ((𝓘(𝕜,U)).prod (𝓘(𝕜,V))) 𝓘(𝕜,E) q (p,y) L) :
    HasFDerivAt (fun z : U × V => chartAt E (q (p,y))
      (q ((chartAt U p).symm z.1,(chartAt V y).symm z.2)))
      L (chartAt U p p,chartAt V y y) := by
  have hw : HasFDerivWithinAt (fun z : U × V => chartAt E (q (p,y))
      (q ((chartAt U p).symm z.1,(chartAt V y).symm z.2))) L
      (Set.range ((𝓘(𝕜,U)).prod (𝓘(𝕜,V)))) (chartAt U p p,chartAt V y y) := h.2
  have hr : Set.range ((𝓘(𝕜,U)).prod (𝓘(𝕜,V))) = Set.univ :=
    Set.range_eq_univ.mpr (fun z => ⟨z,rfl⟩)
  rw [hr,hasFDerivWithinAt_univ] at hw
  exact hw

private theorem derivativeValue {U V P Y : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace U P]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {g : P → Y} {p : P} {L : U →L[ℝ] V}
    (h : HasMFDerivAt 𝓘(ℝ,U) 𝓘(ℝ,V) g p L) (u : U) :
    tangentD ℝ U V g p u = L u :=
  congrArg (fun A : U →L[ℝ] V => A u)
    ((coordinateD h.mdifferentiableAt.hasMFDerivAt).unique (coordinateD h))

private theorem identityD {U P : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace P] [ChartedSpace U P]
    {g : P → P} {p : P} {L : U →L[ℝ] U}
    (h : HasMFDerivAt 𝓘(ℝ,U) 𝓘(ℝ,U) g p L)
    (he : ∀ᶠ z in 𝓝 p, g z = z) (u : U) : L u = u := by
  have hd := coordinateD h
  have h₀ : g p = p := he.self_of_nhds
  rw [h₀] at hd
  let c := chartAt U p
  have hp : p ∈ c.source := mem_chart_source U p
  have ht : c p ∈ c.target := c.map_source hp
  have hinv : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have hc : Tendsto c.symm (𝓝 (c p)) (𝓝 (c.symm (c p))) :=
      c.symm.continuousAt ht
    rwa [c.left_inv hp] at hc
  have hi : HasFDerivAt (fun z => c (g (c.symm z)))
      (ContinuousLinearMap.id ℝ U) (c p) := by
    apply (ContinuousLinearMap.id ℝ U).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hinv.eventually he,c.open_target.mem_nhds ht] with z hz hzt
    change c (g (c.symm z)) = z
    exact (congrArg (fun w => c w) hz).trans (c.right_inv hzt)
  exact congrArg (fun A : U →L[ℝ] U => A u) (hd.unique hi)

variable {U V E P Y X : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace P] [ChartedSpace U P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace E X]

private theorem asReal {g : P → Y} {p : P}
    (h : MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,V) g p) :
    HasMFDerivAt 𝓘(ℝ,U) 𝓘(ℝ,V) g p
      ((tangentD ℂ U V g p).restrictScalars ℝ) :=
  ⟨h.continuousAt,((coordinateD h.hasMFDerivAt).restrictScalars ℝ).hasFDerivWithinAt⟩

private theorem asRealPair {q : P × Y → X} {p : P} {y : Y}
    (h : MDifferentiableAt ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q (p,y)) :
    HasMFDerivAt ((𝓘(ℝ,U)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) q (p,y)
      ((mfderiv ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q (p,y) :
        (U × V) →L[ℂ] E).restrictScalars ℝ) :=
  ⟨h.continuousAt,((coordinatePairD h.hasMFDerivAt).restrictScalars ℝ).hasFDerivWithinAt⟩

private theorem asComplex {g : P → Y} {p : P}
    (h : MDifferentiableAt 𝓘(ℝ,U) 𝓘(ℝ,V) g p)
    (hi : ∀ u : U, tangentD ℝ U V g p (Complex.I • u) =
      Complex.I • tangentD ℝ U V g p u) :
    MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,V) g p := by
  let F : U → V := fun z => chartAt V (g p) (g ((chartAt U p).symm z))
  have hF : DifferentiableAt ℂ F (chartAt U p p) :=
    complex_of_real (coordinateD h.hasMFDerivAt) hi
  have hL : HasMFDerivAt 𝓘(ℂ,U) 𝓘(ℂ,V) g p
      (fderiv ℂ F (chartAt U p p)) :=
    ⟨h.continuousAt,hF.hasFDerivAt.hasFDerivWithinAt⟩
  exact hL.mdifferentiableAt

private theorem baseAxis (p : P) (y : Y) :
    HasMFDerivAt 𝓘(ℝ,U) ((𝓘(ℝ,U)).prod (𝓘(ℝ,V)))
      (fun z : P => (z,y)) p (ContinuousLinearMap.inl ℝ U V) := by
  let a := chartAt U p
  have hp : p ∈ a.source := mem_chart_source U p
  have hd : HasFDerivAt (fun z : U => (a (a.symm z),chartAt V y y))
      (ContinuousLinearMap.inl ℝ U V) (a p) := by
    apply (leftAxis (a p) (chartAt V y y)).congr_of_eventuallyEq
    filter_upwards [a.open_target.mem_nhds (a.map_source hp)] with z hz
    exact congrArg (fun w => (w,chartAt V y y)) (a.right_inv hz)
  exact ⟨(continuous_id.prodMk continuous_const).continuousAt,hd.hasFDerivWithinAt⟩

private theorem fiberAxis (p : P) (y : Y) :
    HasMFDerivAt 𝓘(ℝ,V) ((𝓘(ℝ,U)).prod (𝓘(ℝ,V)))
      (fun z : Y => (p,z)) y (ContinuousLinearMap.inr ℝ U V) := by
  let c := chartAt V y
  have hy : y ∈ c.source := mem_chart_source V y
  have hd : HasFDerivAt (fun z : V => (chartAt U p p,c (c.symm z)))
      (ContinuousLinearMap.inr ℝ U V) (c y) := by
    apply (rightAxis (chartAt U p p) (c y)).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with z hz
    exact congrArg (fun w => (chartAt U p p,w)) (c.right_inv hz)
  exact ⟨(continuous_const.prodMk continuous_id).continuousAt,hd.hasFDerivWithinAt⟩

/-- Differential of the quotient after restriction to a real reduction. -/
private theorem reductionD {D R : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace R] [ChartedSpace D R]
    {j : R → P} {r : R} {q : P × Y → X}
    (hj : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,U) j r)
    (hq : MDifferentiable ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q)
    (y : Y) (w : D × V) :
    (mfderiv ((𝓘(ℝ,D)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E)
      (fun z : R × Y => q (j z.1,z.2)) (r,y) : (D × V) →L[ℝ] E) w =
    (mfderiv ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q (j r,y) :
      (U × V) →L[ℂ] E) (tangentD ℝ D U j r w.1,w.2) := by
  let a := chartAt D r
  let c := chartAt V y
  let z := (a r,c y)
  have hy : y ∈ c.source := mem_chart_source V y
  have hs : ContinuousAt (Prod.snd : D × V → V) z := continuous_snd.continuousAt
  have h₁ := (coordinateD hj.hasMFDerivAt).comp z
    (ContinuousLinearMap.fst ℝ D V).hasFDerivAt
  have h₂ : HasFDerivAt (fun t : D × V => c (c.symm t.2))
      (ContinuousLinearMap.snd ℝ D V) z := by
    apply (ContinuousLinearMap.snd ℝ D V).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hs (c.open_target.mem_nhds (c.map_source hy))] with t ht
    exact c.right_inv ht
  have hf : Tendsto (Prod.fst : R × Y → R) (𝓝 (r,y)) (𝓝 r) :=
    continuous_fst.continuousAt
  have hu : Tendsto j (𝓝 r) (𝓝 (j r)) := hj.continuousAt
  have hfirst : ContinuousAt (fun t : R × Y => j t.1) (r,y) := hu.comp hf
  have hsecond : ContinuousAt (Prod.snd : R × Y → Y) (r,y) :=
    continuous_snd.continuousAt
  have hp : HasMFDerivAt ((𝓘(ℝ,D)).prod (𝓘(ℝ,V)))
      ((𝓘(ℝ,U)).prod (𝓘(ℝ,V)))
      (fun t : R × Y => (j t.1,t.2)) (r,y)
      (((tangentD ℝ D U j r).comp (ContinuousLinearMap.fst ℝ D V)).prod
        (ContinuousLinearMap.snd ℝ D V)) :=
    ⟨hfirst.prodMk hsecond,(h₁.prodMk h₂).hasFDerivWithinAt⟩
  have hd := (asRealPair (hq (j r,y))).comp (r,y) hp
  exact congrArg (fun L : (D × V) →L[ℝ] E => L w)
    ((coordinatePairD hd.mdifferentiableAt.hasMFDerivAt).unique (coordinatePairD hd))

end Differentials

section Frames

variable {B G U V E S H P Y X : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace G H]
  [TopologicalSpace P] [ChartedSpace U P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace E X]
  [MulAction H Y]
  {π : PrincipalAtlas ℂ B G U S H P}
  (Q : AssociatedQuotient π V E Y X)

/-- Freeness follows from the uniqueness clause in the principal torsor. -/
private theorem frameInjective (p : P) :
    Function.Injective (fun y : Y => Q.q (p,y)) := by
  intro y y' he
  obtain ⟨g,hg,hy⟩ := (Q.orbits p y p y').mp he
  obtain ⟨k,_,hk⟩ := π.torsor p p rfl
  have hg₁ : g = (1 : H) :=
    (hk g hg.symm).trans (hk 1 (π.rightOne p)).symm
  rw [hg₁,one_smul] at hy
  exact hy

/-- Every point of the entire fiber has a representative in any fixed
principal frame over its base point. -/
private theorem frameOnto (p : P) (x : X) (hx : Q.f x = π.proj p) :
    ∃ y : Y, Q.q (p,y) = x := by
  obtain ⟨u,v,_,_,hr⟩ := Q.sections x
  have he : Q.q (u x,v x) = x := hr.self_of_nhds
  have hb : π.proj p = π.proj (u x) :=
    hx.symm.trans ((congrArg Q.f he.symm).trans (Q.over (u x) (v x)))
  obtain ⟨g,hg,_⟩ := π.torsor p (u x) hb
  exact ⟨g • v x,((Q.orbits p (g • v x) (u x) (v x)).mpr
    ⟨g,hg.symm,rfl⟩).trans he⟩

/-- The inverse fiber coordinate is obtained from a principal chart
and the smooth local representatives of the quotient. Differentiating
the two inverse identities proves complex linearity of its differential
and identifies the whole vertical tangent space. -/
private theorem frameCoordinate (p : P) (y : Y) :
    (∃ d : X → Y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) d (Q.q (p,y)) ∧
      d (Q.q (p,y)) = y ∧
      ∀ᶠ z in 𝓝 (Q.q (p,y)), Q.f z = π.proj p → Q.q (p,d z) = z) ∧
    (∀ u : E, tangentD ℂ E B Q.f (Q.q (p,y)) u = 0 →
      ∃ w : V, (mfderiv ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) Q.q (p,y) :
        (U × V) →L[ℂ] E) (0,w) = u) := by
  let x := Q.q (p,y)
  obtain ⟨O,σ,τ,hO,hp,hσ,hτ⟩ := π.frames (π.proj p)
  obtain ⟨u,v,hu,hv,hrep⟩ := Q.sections x
  let k := τ p
  let s : S → P := fun z => π.act (σ z,k)
  let d : X → Y := fun z => k⁻¹ • (τ (u z) • v z)
  have hpx : Q.f x = π.proj p := Q.over p y
  have hxO : Q.f x ∈ O := by
    rw [hpx]
    exact hp
  have hpu : π.proj (u x) ∈ O := by
    have hx : Q.q (u x,v x) = x := hrep.self_of_nhds
    rw [← Q.over (u x) (v x),hx]
    exact hxO
  have hsx : s (Q.f x) = p := by
    rw [hpx]
    exact (hτ p hp).1
  have hσx : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,U) σ (Q.f x) :=
    (hσ _ hxO).2.1.mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,G) (fun _ : S => k) (Q.f x) := by
    apply mdifferentiableAt_const
  have hsec : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,U) s (Q.f x) :=
    ((π.regularAct (σ (Q.f x),k)).mdifferentiableAt (by simp)).comp (Q.f x)
      (hσx.hasMFDerivAt.prodMk hk.hasMFDerivAt).mdifferentiableAt
  have ht := (asReal ((hτ (u x) hpu).2.mdifferentiableAt (by simp))).mdifferentiableAt.comp x
    (hu.mdifferentiableAt (by simp))
  have hm := (asRealPair (Q.actionHol (τ (u x),v x))).mdifferentiableAt.comp x
    (ht.hasMFDerivAt.prodMk (hv.mdifferentiableAt (by simp)).hasMFDerivAt).mdifferentiableAt
  have hk' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) (fun _ : X => k⁻¹) x := by
    apply mdifferentiableAt_const
  have hcomp := (asRealPair (Q.actionHol (k⁻¹,τ (u x) • v x))).mdifferentiableAt.comp x
    (hk'.hasMFDerivAt.prodMk hm.hasMFDerivAt).mdifferentiableAt
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) d x := hcomp
  have nf : ∀ᶠ z in 𝓝 x, Q.f z ∈ O :=
    (Q.holF x).continuousAt (hO.mem_nhds hxO)
  have hright : ∀ᶠ z in 𝓝 x, Q.q (s (Q.f z),d z) = z := by
    filter_upwards [hrep,nf] with z hz ho
    have e : π.proj (u z) = Q.f z :=
      (Q.over (u z) (v z)).symm.trans (congrArg Q.f hz)
    have ho' : π.proj (u z) ∈ O := by
      rw [e]
      exact ho
    have ht' : π.act (σ (Q.f z),τ (u z)) = u z := by
      rw [← e]
      exact (hτ (u z) ho').1
    calc
      Q.q (s (Q.f z),d z) = Q.q (σ (Q.f z),τ (u z) • v z) := by
        symm
        apply (Q.orbits _ _ _ _).mpr
        refine ⟨k,rfl,?_⟩
        change τ (u z) • v z = k • (k⁻¹ • (τ (u z) • v z))
        rw [← mul_smul,mul_inv_cancel,one_smul]
      _ = Q.q (u z,v z) :=
        (Q.orbits _ _ _ _).mpr ⟨τ (u z),ht'.symm,rfl⟩
      _ = z := hz
  have hi : ∀ᶠ z in 𝓝 x, Q.f z = π.proj p → Q.q (p,d z) = z := by
    filter_upwards [hright] with z hz
    intro he
    rw [he,show s (π.proj p) = p from (hτ p hp).1] at hz
    exact hz
  have hdy : d x = y := frameInjective Q p (hi.self_of_nhds hpx)
  have hleft : ∀ᶠ t in 𝓝 y, d (Q.q (p,t)) = t := by
    have hc : Tendsto (fun z => Q.q (p,z)) (𝓝 y) (𝓝 x) :=
      (fiberMap Q.holQ p y).continuousAt
    filter_upwards [hc.eventually hi] with t ht'
    exact frameInjective Q p (ht' (Q.over p t))
  let T : (U × V) →L[ℂ] E :=
    mfderiv ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) Q.q (p,y)
  let L : E →L[ℝ] V := tangentD ℝ E V d x
  let N : E →L[ℂ] U := (tangentD ℂ B U s (Q.f x)).comp
    (tangentD ℂ E B Q.f x)
  have hd₀ : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,V) d x L := hd.hasMFDerivAt
  have hr (z : E) : T (N z,L z) = z := by
    have hsf := (asReal hsec).comp x (asReal (Q.holF x))
    have hpair := hsf.prodMk hd₀
    have hquot := asRealPair (Q.holQ (s (Q.f x),d x))
    have hchain := hquot.comp x hpair
    have he := identityD hchain hright z
    change (mfderiv ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) Q.q
        (s (Q.f x),d x) : (U × V) →L[ℂ] E) (N z,L z) = z at he
    rw [hsx,hdy] at he
    exact he
  have hl (w : V) : L (T (0,w)) = w := by
    have hslice := (asRealPair (Q.holQ (p,y))).comp y
      (fiberAxis (U := U) (V := V) p y)
    have hchain := hd₀.comp y hslice
    have he := identityD hchain hleft w
    exact he
  have hdI (z : E) : L (Complex.I • z) = Complex.I • L z := by
    have he : T (N (Complex.I • z),Complex.I • L z) = Complex.I • z := by
      rw [map_smul N]
      change T (Complex.I • (N z,L z)) = _
      rw [map_smul T,hr z]
    have ha : ((0 : U),L (Complex.I • z) - Complex.I • L z) =
        (N (Complex.I • z),L (Complex.I • z)) -
        (N (Complex.I • z),Complex.I • L z) := by
      apply Prod.ext
      · exact (sub_self (N (Complex.I • z))).symm
      · rfl
    have hzero : T (0,L (Complex.I • z) - Complex.I • L z) = 0 := by
      rw [ha,map_sub,hr (Complex.I • z),he,sub_self]
    apply sub_eq_zero.mp
    exact (hl _).symm.trans ((congrArg (fun a => L a) hzero).trans (map_zero L))
  refine ⟨⟨d,asComplex hd hdI,hdy,hi⟩,?_⟩
  intro z hz
  change tangentD ℂ E B Q.f x z = 0 at hz
  have hn : N z = 0 := by
    change tangentD ℂ B U s (Q.f x) (tangentD ℂ E B Q.f x z) = 0
    rw [hz,map_zero]
  refine ⟨L z,?_⟩
  change T (0,L z) = z
  simpa only [hn] using hr z

end Frames

local instance realFiniteModel (M : ComplexManifold.{0}) :
    FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model

/-- A smooth pure lift is relatively holomorphic if its tangent
coordinates are holomorphic along every holomorphic fiber parameter.
In adapted coordinates the lift has components (b,Γb). Testing every
base tangent b tests all vertical coefficients in RelHolConn_eq. -/
def RelativelyHolomorphic (S X : ComplexManifold.{0})
    (f : X.carrier → S.carrier)
    (L : ∀ x : X.carrier, TangentSequence.HorizontalLift
      (E := X.model) (B := S.model) f x) : Prop :=
  SmoothLift X.model S.model f (fun x b => (L x).val b) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W]
    (g : W → X.carrier) (t : W),
    MDifferentiableAt 𝓘(ℂ,W) 𝓘(ℂ,X.model) g t →
    (∀ᶠ z in 𝓝 t, f (g z) = f (g t)) →
    ∀ b : S.model, DifferentiableAt ℂ
      (fun z => tangentD ℂ X.model X.model (chartAt X.model (g t)) (g z)
        ((L (g z)).val b)) t

/-- The defining orthogonal lift equations include both the projection
and the vertical orthogonality. The equivalence expresses uniqueness
for every point and every base tangent. -/
def OrthogonalLift (S X : ComplexManifold.{0})
    (f : X.carrier → S.carrier)
    (formX : X.carrier → X.model →L[ℝ] X.model →L[ℝ] ℝ)
    (L : ∀ x : X.carrier, TangentSequence.HorizontalLift
      (E := X.model) (B := S.model) f x) : Prop :=
  ∀ (x : X.carrier) (b : S.model) (u : X.model),
    u = (L x).val b ↔
      tangentD ℂ X.model S.model f x u = b ∧
      ∀ v : X.model, tangentD ℂ X.model S.model f x v = 0 → formX x u v = 0

/-- The pure part of Lemma 2.30 for the principal atlas of Lemma 4.26.
The horizontal principal vector is fixed while the fiber point varies.
The local inverse coordinate transfers the result to arbitrary fiber
parameters. -/
private theorem associated_relative
    {S H P Y X : ComplexManifold.{0}}
    [Group H.carrier] [MulAction H.carrier Y.carrier]
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) :
    RelativelyHolomorphic S X Q.f (smoothAssociated Q A).val := by
  refine ⟨(smoothAssociated Q A).property.1,?_⟩
  intro W nW mW g t hg hf b
  obtain ⟨u,v,_,_,hrep⟩ := Q.sections (g t)
  let p := u (g t)
  let y := v (g t)
  have he : Q.q (p,y) = g t := hrep.self_of_nhds
  obtain ⟨d,hd,hdx,hinv⟩ := (frameCoordinate Q p y).1
  rw [he] at hd hdx hinv
  let c := chartAt Y.model y
  have hmem : d (g t) ∈ c.source := by
    rw [hdx]
    exact mem_chart_source Y.model y
  have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c (d (g t)) :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ,Y.model)) (e := c)
      (by apply chart_mem_atlas) hmem
  have hcoord : DifferentiableAt ℂ (fun z => c (d (g z))) t :=
    (readDerivative (hc.comp t (hd.comp t hg)).hasMFDerivAt).differentiableAt
  have h₀ : DifferentiableAt ℂ
      (fun z : Y.model =>
        let x := Q.q (p,(chartAt Y.model y).symm z)
        tangentD ℂ X.model X.model (chartAt X.model (Q.q (p,y))) x
          (((smoothAssociated Q A).val x).val b))
      (chartAt Y.model y y) := by
    simpa only [(smoothAssociated Q A).property.2] using
      (parameterInChart (U := P.model) (V := Y.model) (E := X.model)
        (q := Q.q) Q.holQ Q.smoothQ p y (A.horizontal p b))
  rw [he] at h₀
  let e : X.carrier → X.model := fun x =>
    tangentD ℂ X.model X.model (chartAt X.model (g t)) x
      (((smoothAssociated Q A).val x).val b)
  have hh : DifferentiableAt ℂ (fun w => e (Q.q (p,c.symm w)))
      (c (d (g t))) := by
    rw [hdx]
    exact h₀
  have hbase : Q.f (g t) = π.proj p :=
    (congrArg Q.f he.symm).trans (Q.over p y)
  have hnear : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
  have hnear' : Tendsto (fun z => d (g z)) (𝓝 t) (𝓝 (d (g t))) :=
    (show Tendsto d (𝓝 (g t)) (𝓝 (d (g t))) from hd.continuousAt).comp hnear
  apply (hh.comp t hcoord).congr_of_eventuallyEq
  filter_upwards [hf,hnear.eventually hinv,hnear' (c.open_source.mem_nhds hmem)]
    with z hz hgz hcz
  change e (g z) = e (Q.q (p,c.symm (c (d (g z)))))
  rw [c.left_inv hcz,hgz (hz.trans hbase)]

private theorem vanishingValue {D K : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {L : D →L[ℝ] K} {v : D} (h : v = 0) : L v = 0 := by
  rw [h,map_zero]

private theorem vanishingDifference {K : Type} [AddGroup K]
    {u v : K} (hu : u = 0) (hv : v = 0) : u - v = 0 := by
  rw [hu,hv,sub_self]

private theorem vanishingDerivative {D K : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : D → K} {x v : D} (h : ∀ z, g z = 0) :
    fderiv ℝ g x v = 0 := by
  have hd : HasFDerivAt g (0 : D →L[ℝ] K) x := by
    rw [show g = (fun _ => 0) from funext h]
    apply hasFDerivAt_const
  exact congrArg (fun L : D →L[ℝ] K => L v)
    (hd.differentiableAt.hasFDerivAt.unique hd)

section Reduction

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
  (C : CompactLieInclusion H.model K H.carrier J)
  (i : ReductionAtlas π C D R)
  (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
  (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)

/-- The chart-independent calculation of Lemma 4.26. The projection
identity comes from Q.over. Unitarity and the principal decomposition
identify the two horizontal vectors. The vertical range calculation
above permits direct application of the mixed coupling identity. -/
private theorem reducedLift
    (hA : IsUnitary i A AK)
    (M : HamiltonianFiber C Y.model Y.carrier)
    (omegaX : RelativeKahlerOn Q) (hInd : IsInduced Q i AK M omegaX)
    (r : R) (y : Y.carrier) (b : S.model) :
    tangentD ℂ X.model S.model Q.f (Q.q (i.inc r,y))
      (((smoothAssociated Q A).val (Q.q (i.inc r,y))).val b) = b ∧
    ∀ v : X.model, tangentD ℂ X.model S.model Q.f (Q.q (i.inc r,y)) v = 0 →
      omegaX.form (Q.q (i.inc r,y))
        (((smoothAssociated Q A).val (Q.q (i.inc r,y))).val b) v = 0 := by
  let p := i.inc r
  let x := Q.q (p,y)
  let T : (P.model × Y.model) →L[ℂ] X.model :=
    mfderiv ((𝓘(ℂ,P.model)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,X.model) Q.q (p,y)
  let z : X.model := ((smoothAssociated Q A).val x).val b
  have hd := (asRealPair (Q.holQ (p,y))).comp p
    (baseAxis (U := P.model) (V := Y.model) p y)
  have hz : z = T (A.horizontal p b,0) := by
    have he : tangentD ℝ P.model X.model (fun a : P.carrier => Q.q (a,y)) p
        (A.horizontal p b) = T (A.horizontal p b,0) :=
      derivativeValue hd (A.horizontal p b)
    exact ((smoothAssociated Q A).property.2 p y b).trans he
  change tangentD ℂ X.model S.model Q.f x z = b ∧
    ∀ v : X.model, tangentD ℂ X.model S.model Q.f x v = 0 →
      omegaX.form x z v = 0
  constructor
  · rw [hz]
    have hc := (asReal (Q.holF x)).comp p hd
    have he : tangentD ℝ P.model S.model
        (fun a : P.carrier => Q.f (Q.q (a,y))) p (A.horizontal p b) =
        tangentD ℂ X.model S.model Q.f x (T (A.horizontal p b,0)) :=
      derivativeValue hc (A.horizontal p b)
    have hf : (fun a : P.carrier => Q.f (Q.q (a,y))) = π.proj :=
      funext (fun a => Q.over a y)
    rw [hf] at he
    have hπ := asReal ((π.regularProj p).mdifferentiableAt (by simp))
    exact he.symm.trans ((derivativeValue hπ (A.horizontal p b)).trans (A.splits p b))
  · intro v hv
    obtain ⟨w,hw⟩ := (frameCoordinate Q p y).2 v hv
    have hip : tangentD ℝ D P.model i.inc r (AK.horizontal r b) =
        A.horizontal (i.inc r) b := by
      let u := AK.horizontal r b
      have hu : AK.form r u = 0 := AK.kills r b
      have hproj := (asReal ((π.regularProj (i.inc r)).mdifferentiableAt
        (by simp))).comp r ((i.smooth r).mdifferentiableAt (by simp)).hasMFDerivAt
      have he : tangentD ℝ D S.model (π.proj ∘ i.inc) r u =
          tangentD ℂ P.model S.model π.proj (i.inc r)
            (tangentD ℝ D P.model i.inc r u) := derivativeValue hproj u
      have ep : π.proj ∘ i.inc = i.bundle.proj := funext i.over
      rw [ep] at he
      have hb : tangentD ℂ P.model S.model π.proj (i.inc r)
          (tangentD ℝ D P.model i.inc r u) = b :=
        he.symm.trans (AK.splits r b)
      have hdec := A.decompose (i.inc r) (tangentD ℝ D P.model i.inc r u)
      simp only [hb,hA r u,hu,map_zero,add_zero] at hdec
      exact hdec.symm
    let W : (D × Y.model) →L[ℝ] X.model :=
      mfderiv ((𝓘(ℝ,D)).prod (𝓘(ℝ,Y.model))) 𝓘(ℝ,X.model)
        (fun a : R × Y.carrier => Q.q (i.inc a.1,a.2)) (r,y)
    have hW (a : D × Y.model) : W a =
        T (tangentD ℝ D P.model i.inc r a.1,a.2) :=
      reductionD (j := i.inc) (r := r) (q := Q.q)
        ((i.smooth r).mdifferentiableAt (by simp)) Q.holQ y a
    have hwz : W (AK.horizontal r b,0) = z := by
      rw [hW]
      change T (tangentD ℝ D P.model i.inc r (AK.horizontal r b),0) = z
      rw [hip]
      exact hz.symm
    have hwv : W (0,w) = v := by
      rw [hW]
      change T (tangentD ℝ D P.model i.inc r 0,w) = v
      rw [map_zero]
      exact hw
    /- Li–Sheng, eq:symplectic_coupling, line 1776. The two summands
       of variation a c differentiate the coefficient of ⟨μ,A_K⟩ on
       the constant coordinate vector c in the two factor charts.
       Expanding the pullback on arbitrary pairs checks the fiber term,
       the order of antisymmetrization and the overall minus sign. -/
    let ψ : D → R := (chartAt D r).symm
    let χ : Y.model → Y.carrier := (chartAt Y.model y).symm
    let variation (a c : D × Y.model) : ℝ :=
      fderiv ℝ (fun s : D =>
        M.moment y (AK.form (ψ s) (tangentD ℝ D D ψ s c.1)))
        (chartAt D r r) a.1 +
      fderiv ℝ (fun t : Y.model => M.moment (χ t) (AK.form r c.1))
        (chartAt Y.model y y) a.2
    have hpull (a c : D × Y.model) :
        omegaX.form x (W a) (W c) =
          M.form y a.2 c.2 - (variation a c - variation c a) := by
      have h := hInd r y a c
      simp only [symplecticCoupling, productExterior, productVariation,
        coefficientDerivative] at h
      exact h
    /- For arbitrary u the reversed variation contributes the positive
       pairing ⟨dμ_y(t),A_K(u)⟩. Horizontality is used only afterwards. -/
    have mixed (u : D) (t : Y.model) :
        omegaX.form x (W (u,0)) (W (0,t)) =
          tangentD ℝ Y.model (K →L[ℝ] ℝ) M.moment y t (AK.form r u) := by
      have hforward : variation (u,0) (0,t) = 0 := by
        simp only [variation, map_zero, add_zero]
        exact vanishingDerivative (fun _ => rfl)
      have hreverse : variation (0,t) (u,0) =
          tangentD ℝ Y.model (K →L[ℝ] ℝ) M.moment y t (AK.form r u) := by
        simp only [variation, map_zero, zero_add]
        let ev : (K →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (AK.form r u)
        have hμ := (M.smoothMoment y).mdifferentiableAt (by simp)
        have hpair := ev.hasFDerivAt.comp (chartAt Y.model y y)
          (readDerivative hμ.hasMFDerivAt)
        exact congrArg (fun L : Y.model →L[ℝ] ℝ => L t)
          (hpair.differentiableAt.hasFDerivAt.unique hpair)
      rw [hpull,hforward,hreverse]
      simp
    rw [← hwz,← hwv]
    exact (mixed (AK.horizontal r b) w).trans (vanishingValue (AK.kills r b))

/-- Li–Sheng, Corollary 4.27. The induced relatively Kähler form has
a globally defined, relatively holomorphic orthogonal pure connection.
Every expression of this connection by the imported native horizontal
lift is relatively holomorphic as well. -/
theorem induced_form_relatively_holomorphic
    (hA : IsUnitary i A AK)
    (M : HamiltonianFiber C Y.model Y.carrier)
    (omegaX : RelativeKahlerOn Q) (hInd : IsInduced Q i AK M omegaX) :
    (∃ L : ∀ x : X.carrier, TangentSequence.HorizontalLift
        (E := X.model) (B := S.model) Q.f x,
      OrthogonalLift S X Q.f omegaX.form L ∧ RelativelyHolomorphic S X Q.f L) ∧
    ∀ (a : X.carrier → TangentSequence.AdaptedChart
      (E := X.model) (B := S.model) Q.f Y.model)
      (ha : ∀ x, x ∈ (a x).chart.source),
      RelativelyHolomorphic S X Q.f
        (fun x => nativeComplexHorizontalLift (a x) (ha x) (omegaX.form x)
          (omegaX.nondegenerate x) (omegaX.type11 x)) := by
  have hrel := associated_relative (S := S) (H := H) (P := P) (Y := Y) (X := X)
    π Q A
  refine ⟨⟨(smoothAssociated Q A).val,?_,hrel⟩,?_⟩
  · intro x b
    obtain ⟨O,σ,τ,hO,hx,hσ,hτ⟩ := i.bundle.frames (Q.f x)
    let r := σ (Q.f x)
    have hp : Q.f x = π.proj (i.inc r) :=
      ((i.over r).trans (hσ (Q.f x) hx).1).symm
    obtain ⟨y,hy⟩ := frameOnto Q (i.inc r) x hp
    have h := reducedLift (S := S) (H := H) (P := P) (Y := Y) (X := X)
      π C i Q A AK hA M omegaX hInd r y b
    rw [hy] at h
    obtain ⟨hsplit,horth⟩ := h
    intro u
    constructor
    · intro hu
      rw [hu]
      exact ⟨hsplit,horth⟩
    · intro hu
      obtain ⟨hbase,hvert⟩ := hu
      have hnd := omegaX.nondegenerate x
      change ∀ z : X.model, tangentD ℂ X.model S.model Q.f x z = 0 →
        (∀ v : X.model, tangentD ℂ X.model S.model Q.f x v = 0 →
          omegaX.form x z v = 0) → z = 0 at hnd
      let z : X.model := ((smoothAssociated Q A).val x).val b
      let df : X.model →L[ℂ] S.model := tangentD ℂ X.model S.model Q.f x
      let formAtX : X.model →L[ℝ] X.model →L[ℝ] ℝ := omegaX.form x
      have he : df u = df z := hbase.trans hsplit.symm
      have hker : df (u - z) = 0 :=
        (map_sub df u z).trans (sub_eq_zero.mpr he)
      have hrad (w : X.model) (hw : df w = 0) : formAtX (u - z) w = 0 := by
        have hsub : formAtX (u - z) w = formAtX u w - formAtX z w :=
          congrArg (fun l : X.model →L[ℝ] ℝ => l w) (map_sub formAtX u z)
        exact hsub.trans (vanishingDifference (hvert w hw) (horth w hw))
      exact sub_eq_zero.mp (hnd (u - z) hker hrad)
  · intro a ha
    rw [connection_coincidence (S := S) (H := H) (P := P) (Y := Y) (X := X)
      π C i Q A AK hA M omegaX hInd a ha]
    exact hrel

end Reduction

end

end NzLean.RelativelyKahlerFibrations.Corollary427
