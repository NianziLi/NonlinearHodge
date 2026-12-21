import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveEnergyLimit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveFourPairing
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveLocalStokes

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]


variable {om : Forms n Y} {a b : OneForm n Y}

private theorem exterior_diag (b : Coord n → Covector n) (x v : Coord n) :
    localExterior b x v v = 0 := by
  rw [localExterior,altJet_apply,sub_self]

private theorem pull_at_exterior {g : Coord n → Coord n} {x : Coord n}
    (hg : ContDiffAt ℝ ∞ g x) {b : Coord n → Covector n} (hb : ContDiffAt ℝ ∞ b (g x)) :
    ContDiffAt ℝ ∞ (fun z => (b (g z)).comp (fderiv ℝ g z)) x ∧ ∀ v w,
      localExterior (fun z => (b (g z)).comp (fderiv ℝ g z)) x v w =
      localExterior b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  refine ⟨(hb.comp x hg).clm_comp hd, fun v w => ?_⟩
  have h := ((hb.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hd.differentiableAt (by simp)).hasFDerivAt)
  have H (v w : Coord n) :
      fderiv ℝ (fun z => (b (g z)).comp (fderiv ℝ g z)) x v w =
      b (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
        fderiv ℝ b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
    change fderiv ℝ (fun z => ((b ∘ g) z).comp (fderiv ℝ g z)) x v w = _
    rw [h.fderiv]
    rfl
  simp only [localExterior,altJet_apply,H]
  rw [hg.isSymmSndFDerivAt (by simp) v w,add_sub_add_left_eq_sub]

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

theorem exterior_displacement (ha : SmoothCovectorField a) (c d : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) (v w : Coord n) :
    localExterior (a c) x v w = localExterior (a d) (changeParam c d x)
      (fderiv ℝ (changeParam c d) x v) (fderiv ℝ (changeParam c d) x w) := by
  have hc := allPatchesSmooth c
  have hd := allPatchesSmooth d
  have he : a c =ᶠ[𝓝 x] fun z =>
      (a d (changeParam c d z)).comp (fderiv ℝ (changeParam c d) z) := by
    filter_upwards [c.openDom.mem_nhds hx,
      (c.hol _ hx).continuousAt (d.openImage.mem_nhds hi)] with z hz hz'
    exact ContinuousLinearMap.ext fun u => (ha.2 c d hc hd z hz hz' u).symm
  have hh := pull_at_exterior
    ((overlap_transition hc hd hx hi).restrict_scalars ℝ)
    (ha.1 d hd _ (show changeParam c d x ∈ d.dom from (readSpec d hi).1))
  unfold localExterior
  rw [he.fderiv_eq]
  exact hh.2 v w

def localPair (om : Forms n Y) (a b : OneForm n Y) (c : Patch n Y)
    (x : Coord n) : ℝ :=
  pairFour (om c x) (localExterior (a c) x) (localExterior (b c) x)

theorem localPair_change (ho : Kahler om) (ha : SmoothCovectorField a)
    (hb : SmoothCovectorField b) (c d : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) :
    localPair om a b c x = localPair om a b d (changeParam c d x) := by
  obtain ⟨hy,hg,ht⟩ := transition_data c d hx hi
  exact pairFour_change ho c d hx hy (fderiv ℝ (changeParam c d) x)
    (change_complex (allPatchesSmooth c) (allPatchesSmooth d) hx hi)
    (ho.2 c d x _ hx hy hg ht) _ _ _ _ (exterior_displacement ha c d hx hi)
    (exterior_displacement hb c d hx hi) (exterior_diag _ _) (exterior_diag _ _)

variable [T2Space Y]

theorem localPair_continuous (ho : Kahler om) (ha : SmoothCovectorField a)
    (hb : SmoothCovectorField b) (c : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) : ContinuousAt (localPair om a b c) x := by
  have hd {u : OneForm n Y} (hu : SmoothCovectorField u) (v w : Coord n) :
      ContinuousAt (fun z => localExterior (u c) z v w) x := by
    have hf := (hu.1 c (allPatchesSmooth c) x hx).continuousAt_fderiv (by simp)
    have hh (i j : Coord n) : ContinuousAt (fun z => fderiv ℝ (u c) z i j) x :=
      (hf.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact (hh v w).sub (hh w v)
  have h (i j) := (poisson_smooth ho c i j hx).continuousAt
  have h₄ (i j k l) : ContinuousAt (fun z => fourCoeff (om c z) i j k l) x :=
    (((h i j).mul (h k l)).sub ((h i k).mul (h j l))).add ((h i l).mul (h j k))
  unfold localPair pairFour
  apply continuousAt_const.mul
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  exact ((h₄ i j k l).mul (hd ha _ _)).mul (hd hb _ _)

def RepresentsPair (om : Forms n Y) (a b : OneForm n Y) (F : Y → ℝ) : Prop :=
  Continuous F ∧ ∀ c : Patch n Y, ∀ x ∈ c.dom, F (c.param x) = localPair om a b c x

theorem global_pair (ho : Kahler om) (ha : SmoothCovectorField a)
    (hb : SmoothCovectorField b) : ∃ F, RepresentsPair om a b F := by
  choose d _ hd using (fun y : Y => smoothPatchCover (n := n) y)
  let F := fun y => localPair om a b (d y) (reader (d y) y)
  have hF (c : Patch n Y) (x) (hx : x ∈ c.dom) :
      F (c.param x) = localPair om a b c x :=
    (localPair_change ho ha hb c _ hx (hd _)).symm
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,hF⟩
  intro y
  let c := d y
  have hy : y ∈ chartSet c := hd y
  have hc := localPair_continuous ho ha hb c (readSpec c hy).1
  apply (hc.comp ((readSpec c hy).2.2.continuousAt)).congr
  filter_upwards [c.openImage.mem_nhds hy] with z hz
  exact (hF c _ (readSpec c hz).1).symm.trans (congrArg F (readSpec c hz).2.1)

private theorem pair_sum {ι : Type*} [Fintype ι] (A S T : Bilinear n)
    (U : ι → Bilinear n) (h : ∀ v w, S v w = ∑ p, U p v w) :
    pairFour A S T = ∑ p, pairFour A (U p) T := by
  unfold pairFour
  rw [← Finset.mul_sum]
  apply congrArg ((4 : ℝ)⁻¹ * ·)
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h,Finset.mul_sum,Finset.sum_mul]

def splitOne (A : AtlasPartition n Y) (b : OneForm n Y) (p : A.points) : OneForm n Y :=
  fun c x => A.weight p (c.param x) • b c x

omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
theorem splitOne_smooth (A : AtlasPartition n Y) (hb : SmoothCovectorField b)
    (p : A.points) : SmoothCovectorField (splitOne A b p) := by
  refine ⟨fun c hc x hx => ?_,fun c d hc hd x hx hi v => ?_⟩
  · exact ((A.smooth p c hc).contDiffAt (c.openDom.mem_nhds hx)).smul (hb.1 c hc x hx)
  · have hd' : d.param (changeParam c d x) = c.param x := (readSpec d hi).2.1
    simp only [splitOne,smul_apply,hd',hb.2 c d hc hd x hx hi]

omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
theorem splitOne_pair (A : AtlasPartition n Y) (hb : SmoothCovectorField b)
    (c : Patch n Y) (hc : SmoothPatch c) (x : Coord n) (hx : x ∈ c.dom) :
    localPair om b b c x = ∑ p, localPair om (splitOne A b p) b c x := by
  apply pair_sum _ _ _ (fun p => localExterior (splitOne A b p c) x)
  intro v w
  have h : b c = fun z => ∑ p, splitOne A b p c z := by
    ext z u
    simp only [splitOne,← Finset.sum_smul,A.partition,one_smul]
  have hh := fderiv_fun_sum (A := fun p => splitOne A b p c) (u := Finset.univ)
    (fun p _ => ((splitOne_smooth A hb p).1 c hc x hx).differentiableAt (by simp))
  unfold localExterior
  rw [h,altJet_apply,hh]
  simp only [sum_apply,altJet_apply,Finset.sum_sub_distrib]

private theorem pair_const_zero (α β : Coord n → Covector n) (A : Bilinear n)
    (x : Coord n) (h : α =ᶠ[𝓝 x] fun _ => 0) :
    pairFour A (localExterior α x) (localExterior β x) = 0 := by
  simp [localExterior,altJet_apply,h.fderiv_eq,pairFour]

theorem splitOne_supported (A : AtlasPartition n Y) (p : A.points) {F : Y → ℝ}
    (hF : RepresentsPair om (splitOne A b p) b F) (y : Y)
    (hy : y ∉ (A.chart p).param '' tsupport (chartCut A p)) : F y = 0 := by
  let d := A.chart p
  let K := d.param '' tsupport (chartCut A p)
  have ht : Test d (chartCut A p) := A.local_spec p
  have hk : IsCompact K := ht.2.1.isCompact.image_of_continuousOn
    (fun z hz => (d.hol z (ht.2.2 hz)).continuousAt.continuousWithinAt)
  obtain ⟨c,_,⟨x,hx,rfl⟩⟩ := smoothPatchCover (n := n) y
  rw [hF.2 c x hx]
  apply pair_const_zero
  filter_upwards [(c.hol x hx).continuousAt (hk.isClosed.isOpen_compl.mem_nhds hy)] with z hz
  have hw : A.weight p (c.param z) = 0 := by
    by_cases h : c.param z ∈ chartSet d
    · obtain ⟨w,hw,hw'⟩ := h
      have hn : w ∉ tsupport (chartCut A p) := fun h => hz ⟨w,h,hw'⟩
      have hh := image_eq_zero_of_notMem_tsupport hn
      change d.dom.indicator (A.weight p ∘ d.param) w = 0 at hh
      rwa [indicator_of_mem hw,Function.comp_apply,hw'] at hh
    · exact A.supp p _ h
  simp only [splitOne,hw,zero_smul]

theorem splitOne_integral (ho : Kahler om) (hb : SmoothCovectorField b)
    (A : AtlasPartition n Y) (p : A.points) {F : Y → ℝ}
    (hF : RepresentsPair om (splitOne A b p) b F) :
    (∫ y, F y ∂kahlerVolume om) = 0 := by
  let c := A.chart p
  let χ := chartCut A p
  let K := tsupport χ
  let α := fun z => χ z • b c z
  have hχ : Test c χ := A.local_spec p
  have hk : IsCompact K := hχ.2.1.isCompact
  have hi : K ⊆ c.dom := hχ.2.2
  have hα : tsupport α ⊆ K := tsupport_smul_subset_left χ (b c)
  have hβ (x) (hx : x ∈ c.dom) := hb.1 c (A.smooth_chart p) x hx
  have hs : ContDiff ℝ ∞ α := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ c.dom
    · exact hχ.1.contDiffAt.smul (hβ _ hx)
    · have hn : x ∉ tsupport α := fun h => hx (hi (hα h))
      exact (contDiffAt_const (c := (0 : Covector n))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  have he := localStokesFour ho c α (b c) hs (hχ.2.1.smul_right (f' := b c))
    (hα.trans hi) (fun x hx => (hβ x hx).contDiffWithinAt)
  let f := fun z => symplecticDensity (om c z) *
    pairFour (om c z) (localExterior α z) (localExterior (b c) z)
  have h0 (z) (hz : z ∉ K) : f z = 0 := by
    have hn : z ∉ tsupport α := fun h => hz (hα h)
    unfold f
    rw [pair_const_zero _ _ _ _ (notMem_tsupport_iff_eventuallyEq.mp hn),mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (splitOne_supported A p hF),
    volumeIntegralChart ho c hk hi _ hF.1]
  refine (setIntegral_congr_fun (g := f) hk.measurableSet ?_).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero h0).trans he)
  intro z hz
  have hg : α =ᶠ[𝓝 z] splitOne A b p c := by
    filter_upwards [c.openDom.mem_nhds (hi hz)] with w hw
    change c.dom.indicator (A.weight p ∘ c.param) w • b c w = _
    rw [indicator_of_mem hw]
    rfl
  unfold f
  change symplecticDensity (om c z) * F (c.param z) = _
  simp only [hF.2 c z (hi hz),localPair,localExterior,hg.fderiv_eq]

variable [CompactSpace Y]

/-- The global Stokes identity for the square of a smooth exact two-form.
Each localized primitive has compact support inside a single chart. -/
theorem globalStokesFour (ho : Kahler om) (hb : SmoothCovectorField b)
    {F : Y → ℝ} (hF : RepresentsPair om b b F) :
    (∫ y, F y ∂kahlerVolume om) = 0 := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  obtain ⟨A⟩ := finiteAtlasPartition n Y
  choose G hG using (fun p : A.points => global_pair ho (splitOne_smooth A hb p) hb)
  have he : F = fun y => ∑ p, G p y := by
    funext y
    obtain ⟨c,hc,⟨x,hx,rfl⟩⟩ := smoothPatchCover (n := n) y
    rw [hF.2 c _ hx,splitOne_pair A hb c hc x hx]
    exact Finset.sum_congr rfl fun p _ => ((hG p).2 c x hx).symm
  have hi (p) : Integrable (G p) (kahlerVolume om) :=
    (hG p).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,integral_finsetSum Finset.univ (fun p _ => hi p)]
  exact Finset.sum_eq_zero (fun p _ => splitOne_integral ho hb A p (hG p))

theorem smooth_energy_balance (ho : Kahler om) (hb : SmoothCovectorField b) :
    ∃ F, EnergyBalance om b F := by
  obtain ⟨F,hF⟩ := global_pair ho hb hb
  refine ⟨F,hF.1,globalStokesFour ho hb hF,fun c x hx e he => ?_⟩
  rw [hF.2 c x hx,localPair,pairFour_energy ho c hx _ (exterior_diag _ _) he]
  unfold projectedEnergy
  simp only [projected]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
