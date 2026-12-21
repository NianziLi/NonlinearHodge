import NonlinearBKNMorphism.Geometry.Mabuchi.DeckVariations
/-! Transport a deformation with compact support in a single coordinate
domain to all sheets, keeping the prescribed deformation on the chosen
sheet. Compact support makes the extension smooth at the chart boundary. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

namespace ComplexFiberBundle.Geometry.Mabuchi.Equivariant

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {σ : Measure S} {Γ : Type*} [Group Γ]
  {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {A : MetricAtlas d σ} {Z : Type*} [MulAction Γ Z]
  {R : (Joint d → Z) → Joint d → Prop} {f : U → Z}

private lemma switchChart (hR : Stable Γ R) (a : Γ) {z : Rn d}
    (r : Rn d → Rn d) (Q : ℝ → Rn d → Z) {q : Joint d → Z}
    (hr : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ r w)
    (hQ : ∀ᶠ p in 𝓝 (hor (r z)), R (fun w => Q (tm w) (spatial w)) p)
    (he : q =ᶠ[𝓝 (hor z)] fun p => a • Q (tm p) (r (spatial p))) :
    ∀ᶠ p in 𝓝 (hor z), R q p := by
  let φ : Joint d → Joint d := fun p => timeLine (r (spatial p)) (tm p)
  have hd : ∀ᶠ p in 𝓝 (hor z), ContDiffAt ℝ ∞ φ p := by
    filter_upwards [(spatialAt z).eventually hr] with p hp
    have hs : ContDiffAt ℝ ∞ spatial p := spatial.contDiff.contDiffAt
    have ht : ContDiffAt ℝ ∞ tm p := tm.contDiff.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun y => hor (r (spatial y))) p :=
      hor.contDiff.contDiffAt.comp p (hp.comp p hs)
    have hv : ContDiffAt ℝ ∞ (fun _ : Joint d => timeAxis d) p := contDiffAt_const
    exact hu.add (ht.smul hv)
  have h0 : φ (hor z) = hor (r z) := by simp [φ,timeLine]
  have hn := hd.self_of_nhds.continuousAt.tendsto
  rw [h0] at hn
  filter_upwards [hd, hn.eventually hQ, he.eventuallyEq_nhds] with p hp hp' hep
  refine hR a (fun w => Q (tm w) (spatial w)) q φ p hp hp' ?_
  simpa only [φ,lineSpatial,lineTime] using hep

variable [T2Space S]

/-- Prescribe the whole compactly supported deformation, for every time
and every point on the chosen sheet. -/
theorem extendCompact (C : SheetCover A Γ U) (hR : Stable Γ R)
    (hbase : ∀ i a z, z ∈ (A.c i).target →
      ∀ᶠ p in 𝓝 (hor z), R (C.branch (fun _ => f) i a) p)
    (ef : ∀ (a : Γ) y, f (a • y) = a • f y)
    (i : S) (a : Γ) (Q : ℝ → Rn d → Z)
    (hQ : ∀ z ∈ (A.c i).target,
      ∀ᶠ p in 𝓝 (hor z), R (fun w => Q (tm w) (spatial w)) p)
    {K : Set (Rn d)} (hK : IsCompact K) (hsub : K ⊆ (A.c i).target)
    (hzero : ∀ z ∈ (A.c i).target, Q 0 z = f (a • C.lift i z))
    (hoff : ∀ t z, z ∈ (A.c i).target → z ∉ K → Q t z = f (a • C.lift i z)) :
    ∃ F : ℝ → U → Z, Variation C f R F ∧
      (∀ t z, z ∈ (A.c i).target → F t (a • C.lift i z) = Q t z) ∧
      (∀ t y, C.proj y ∉ (A.c i).symm '' K → F t y = f y) := by
  let c := A.c i
  let B := c.symm '' K
  have hB : IsCompact B := hK.image_of_continuousOn (c.continuousOn_symm.mono hsub)
  have hBW : B ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (hsub hz)
  let index (y : U) : Γ :=
    if h : C.proj y ∈ c.source then (C.sheets i y h).exists.choose else 1
  have spec (y : U) (hy : C.proj y ∈ c.source) :
      index y • C.lift i (c (C.proj y)) = y := by
    simp only [index, dite_eq_left hy]
    exact (C.sheets i y hy).exists.choose_spec
  have unique (y : U) {g : Γ} (hy : C.proj y ∈ c.source)
      (ha : g • C.lift i (c (C.proj y)) = y) : index y = g :=
    (C.sheets i y hy).unique (spec y hy) ha
  let F : ℝ → U → Z := fun t y =>
    if C.proj y ∈ c.source then (index y * a⁻¹) • Q t (c (C.proj y)) else f y
  have h0 : F 0 = f := by
    funext y
    by_cases hy : C.proj y ∈ c.source
    · simp only [F, ite_eq_left hy]
      rw [hzero _ (c.map_source hy), ← ef, mul_smul, inv_smul_smul, spec y hy]
    · simp only [F, ite_eq_right hy]
  have hout (t : ℝ) (y : U) (hy : C.proj y ∉ B) : F t y = f y := by
    by_cases hs : C.proj y ∈ c.source
    · have hn : c (C.proj y) ∉ K := fun hk => hy ⟨_,hk,c.left_inv hs⟩
      simp only [F, ite_eq_left hs]
      rw [hoff _ _ (c.map_source hs) hn, ← ef, mul_smul, inv_smul_smul, spec y hs]
    · simp only [F, ite_eq_right hs]
  have heq (t : ℝ) (g : Γ) (y : U) : F t (g • y) = g • F t y := by
    by_cases hy : C.proj y ∈ c.source
    · have hl : index (g • y) = g * index y := by
        refine unique _ ?_ ?_
        · rwa [C.deck]
        · rw [C.deck, mul_smul, spec y hy]
      simp only [F, C.deck, ite_eq_left hy, hl, mul_smul]
    · simp only [F, C.deck, ite_eq_right hy, ef]
  refine ⟨F, ⟨h0, ?_, heq, ⟨B,hB,hout⟩⟩, ?_, hout⟩
  · intro j b z hz
    let s := (A.c j).symm z
    have hs : s ∈ (A.c j).source := (A.c j).map_target hz
    have hsz : A.c j s = z := (A.c j).right_inv hz
    have ht : ∀ᶠ w in 𝓝 z, w ∈ (A.c j).target := (A.c j).open_target.mem_nhds hz
    by_cases h : s ∈ c.source
    · obtain ⟨g,hg⟩ := C.change_lift j i s hs h
      rw [hsz] at hg
      have hu : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∈ c.source :=
        ((A.c j).symm.continuousAt hz).tendsto (c.open_source.mem_nhds h)
      have htr : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (A.tr j i) w := by
        filter_upwards [ht, hu] with w h1 h2
        exact A.change j i w h1 h2
      refine switchChart hR ((b * g) * a⁻¹) (z := z) (A.tr j i) Q
        htr (hQ _ (c.map_source h)) ?_
      filter_upwards [(spatialAt z).eventually ht, (spatialAt z).eventually hu,
        (spatialAt z).eventually hg] with p hp hp' hpg
      have hl : index (b • C.lift j (spatial p)) = b * g := by
        refine unique _ ?_ ?_
        · rwa [C.deck, C.inverse j _ hp]
        · rw [C.deck, C.inverse j _ hp, mul_smul]
          exact congrArg (fun y : U => b • y) hpg.symm
      simp only [SheetCover.branch, F, C.deck, C.inverse j _ hp, ite_eq_left hp', hl,
        MetricAtlas.tr, Function.comp_apply, c]
    · have hsB : s ∉ B := fun h' => h (hBW h')
      have hu : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∉ B :=
        ((A.c j).symm.continuousAt hz).tendsto
          (hB.isClosed.isOpen_compl.mem_nhds hsB)
      have he : C.branch F j b =ᶠ[𝓝 (hor z)] C.branch (fun _ => f) j b := by
        filter_upwards [(spatialAt z).eventually ht, (spatialAt z).eventually hu]
          with p hp hp'
        apply hout
        rwa [C.deck, C.inverse j _ hp]
      filter_upwards [he.eventuallyEq_nhds, hbase j b z hz] with p hp hp'
      refine hR 1 (C.branch (fun _ => f) j b) (C.branch F j b) id p
        contDiffAt_id hp' ?_
      simpa only [id_eq,one_smul] using hp
  · intro t z hz
    have hproj : C.proj (a • C.lift i z) = c.symm z := (C.deck _ _).trans (C.inverse i _ hz)
    have hs : C.proj (a • C.lift i z) ∈ c.source := hproj.symm ▸ c.map_target hz
    have hl : index (a • C.lift i z) = a := by
      apply unique _ hs
      rw [hproj,c.right_inv hz]
    simp only [F, ite_eq_left hs, hl, mul_inv_cancel, one_smul, hproj, c.right_inv hz]

end ComplexFiberBundle.Geometry.Mabuchi.Equivariant
end

/-! Compact support of a variation supplies a common time interval
for regularity on every branch, without compactness of the base. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

namespace ComplexFiberBundle.Geometry.Mabuchi.Equivariant

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {σ : Measure S} {Γ : Type*} [Group Γ]
  {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {A : MetricAtlas d σ} {Z : Type*} [MulAction Γ Z]
  {R : (Joint d → Z) → Joint d → Prop} {f : U → Z}


variable {C : SheetCover A Γ U} {F : ℝ → U → Z}

private lemma onAnySheet (hR : Stable Γ R) (hF : Variation C f R F)
    {t : ℝ} {i j s : S} (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source)
    (h : R (C.branch F i 1) (timeLine (A.c i s) t)) (a : Γ) :
    R (C.branch F j a) (timeLine (A.c j s) t) := by
  let r := A.tr j i
  let z := A.c j s
  let p := timeLine z t
  have hz : z ∈ (A.c j).target := (A.c j).map_source hj
  have hsz : (A.c j).symm z = s := (A.c j).left_inv hj
  have hr : ContDiffAt ℝ ∞ r (spatial p) := by
    rw [show spatial p = z from lineSpatial _ _]
    exact A.change j i z hz (hsz.symm ▸ hi)
  have hd : ContDiffAt ℝ ∞ (warp r) p := by
    have hs : ContDiffAt ℝ ∞ spatial p := spatial.contDiff.contDiffAt
    have ht : ContDiffAt ℝ ∞ tm p := tm.contDiff.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun y => hor (r (spatial y))) p :=
      hor.contDiff.contDiffAt.comp p (hr.comp p hs)
    have hv : ContDiffAt ℝ ∞ (fun _ : Joint d => timeAxis d) p := contDiffAt_const
    exact hu.add (ht.smul hv)
  have he : warp r p = timeLine (A.c i s) t := by
    change warp r (point t z) = _
    rw [warp_point, show r z = A.c i s by simp only [r,MetricAtlas.tr,Function.comp_apply,hsz]]
    rfl
  obtain ⟨g,hg⟩ := C.change_lift j i s hj hi
  refine hR (a*g) (C.branch F i 1) (C.branch F j a) (warp r) p hd (he.symm ▸ h) ?_
  have ht : Tendsto spatial (𝓝 p) (𝓝 z) := by
    simpa only [p,lineSpatial] using spatial.continuous.tendsto p
  filter_upwards [ht.eventually hg] with y hy
  simp only [SheetCover.branch,warp,spatial_point,tm_point,one_smul,hy,r,
    ← mul_smul,hF.equivariant]

variable [T2Space S]

/-- A variation germ at time zero is regular for a uniform time interval
on all charts and all sheets, even on a noncompact source. -/
theorem Variation.uniformTime (hF : Variation C f R F) (hR : Stable Γ R)
    (hbase : ∀ i a z, z ∈ (A.c i).target →
      ∀ᶠ p in 𝓝 (hor z), R (C.branch (fun _ => f) i a) p) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i a z, z ∈ (A.c i).target →
      R (C.branch F i a) (timeLine z t) := by
  obtain ⟨B,hB,hout⟩ := hF.support
  let Good (t : ℝ) (s : S) := ∀ i, s ∈ (A.c i).source → ∀ a : Γ,
    R (C.branch F i a) (timeLine (A.c i s) t)
  have hin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ B, Good t s := by
    apply Cutoff.tube hB
    intro s _
    let e := A.c s
    let w := ((0:ℝ),s)
    let L := fun q : ℝ × S => timeLine (e q.2) q.1
    have hs : s ∈ e.source := A.center s
    have hL : ContinuousAt L w := by
      have h₁ : ContinuousAt (fun q : ℝ × S => e q.2) w :=
        (e.continuousAt hs).comp continuousAt_snd
      have h₂ : ContinuousAt (fun _ : ℝ × S => timeAxis d) w := continuousAt_const
      exact (hor.continuous.continuousAt.comp h₁).add (continuousAt_fst.smul h₂)
    have he : L w = hor (e s) := by simp [L,w,timeLine]
    have ht := hL.tendsto
    rw [he] at ht
    have hu : ∀ᶠ q in 𝓝 w, q.2 ∈ e.source :=
      continuousAt_snd.tendsto (e.open_source.mem_nhds hs)
    filter_upwards [hu, ht.eventually (hF.smooth s 1 _ (e.map_source hs))] with q hq hr
    intro i hi a
    exact onAnySheet hR hF hq hi hr a
  filter_upwards [hin] with t ht
  intro i a z hz
  let s := (A.c i).symm z
  by_cases hs : s ∈ B
  · have he := ht s hs i ((A.c i).map_target hz) a
    rwa [show A.c i s = z from (A.c i).right_inv hz] at he
  · let p := timeLine z t
    let φ : Joint d → Joint d := fun y => hor (spatial y)
    have hd : ContDiffAt ℝ ∞ φ p :=
      hor.contDiff.contDiffAt.comp p spatial.contDiff.contDiffAt
    have hφ : φ p = hor z := by simp only [φ,p,lineSpatial]
    refine hR 1 (C.branch (fun _ => f) i a) (C.branch F i a) φ p hd ?_ ?_
    · rw [hφ]
      exact (hbase i a z hz).self_of_nhds
    · have hv : ∀ᶠ y in 𝓝 z, (A.c i).symm y ∉ B :=
        ((A.c i).symm.continuousAt hz).tendsto
          (hB.isClosed.isOpen_compl.mem_nhds hs)
      have hu : Tendsto spatial (𝓝 p) (𝓝 z) := by
        simpa only [p,lineSpatial] using spatial.continuous.tendsto p
      filter_upwards [hu.eventually hv,hu.eventually ((A.c i).open_target.mem_nhds hz)]
        with y hy hy'
      simp only [SheetCover.branch,one_smul,φ,spatial_hor]
      apply hout
      rwa [C.deck,C.inverse i _ hy']

end ComplexFiberBundle.Geometry.Mabuchi.Equivariant
end

/-! The linear coefficient of a localized, exactly quadratic energy
variation, computed with the Riemannian volume density in one chart. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S]
    {μ : Measure S} {d : ℕ}

/-- Extract the integrated coefficient of degree one from the
criticality of the total energy. Neither integrability of the individual
energies nor an interchange of derivative and integral is needed. -/
theorem chart_integral (B : MetricAtlas d μ) (i : S) {D H : Rn d → ℝ}
    {K : Set (Rn d)} {r : ℝ → S → ℝ}
    (hK : IsCompact K) (hs : K ⊆ (B.c i).target)
    (hd : ContinuousOn D (B.c i).target) (hh : ContinuousOn H (B.c i).target)
    (hoff : ∀ z, z ∈ (B.c i).target → z ∉ K → D z = 0 ∧ H z = 0)
    (hout : ∀ t s, s ∉ (B.c i).source → r t s = 0)
    (hchart : ∀ t z, z ∈ (B.c i).target →
      r t ((B.c i).symm z) = t * D z + t ^ 2 * H z)
    (hcrit : HasDerivAt (fun t => 2 * ∫ s, r t s ∂μ) 0 0) :
    (∫ z in (B.c i).target, B.rho i z * D z ∂volume) = 0 := by
  let e := B.c i
  let L := e.symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hsub : L ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hs hz)
  have hzero (t : ℝ) : Off L (r t) := by
    intro s hs'
    by_cases hy : s ∈ e.source
    · have hz : e s ∉ K := fun h => hs' ⟨e s,h,e.left_inv hy⟩
      obtain ⟨hD,hH⟩ := hoff _ (e.map_source hy) hz
      have he := hchart t (e s) (e.map_source hy)
      rw [show (B.c i).symm (e s) = s from e.left_inv hy,hD,hH] at he
      simpa using he
    · exact hout t s hy
  have hc (t : ℝ) : Continuous (r t) := by
    apply compactContinuous hL (hzero t)
    intro s hs'
    have hy := hsub hs'
    have hn := e.open_target.mem_nhds (e.map_source hy)
    have hct : ContinuousAt (fun z => t * D z + t ^ 2 * H z) (e s) :=
      (continuousAt_const.mul (hd.continuousAt hn)).add
        (continuousAt_const.mul (hh.continuousAt hn))
    apply germContinuous (hct.comp (e.continuousAt hy))
    filter_upwards [e.open_source.mem_nhds hy] with y h
    have he := hchart t (e y) (e.map_source h)
    rw [show (B.c i).symm (e y) = y from e.left_inv h] at he
    exact he.symm
  let w (f : Rn d → ℝ) := e.target.indicator (fun z => B.rho i z * f z)
  have hw (f : Rn d → ℝ) (hf : ContinuousOn f e.target)
      (hz : ∀ z, z ∈ e.target → z ∉ K → f z = 0) : Integrable (w f) volume := by
    have hwo : Off K (w f) := by
      intro z h
      by_cases ht : z ∈ e.target
      · simp [w,ht,hz z ht h]
      · simp [w,ht]
    have hwc : Continuous (w f) := by
      apply compactContinuous hK hwo
      intro z h
      have ht := e.open_target.mem_nhds (hs h)
      apply germContinuous ((B.rho_smooth i _ (hs h)).continuousAt.mul (hf.continuousAt ht))
      filter_upwards [ht] with y hy
      exact (Set.indicator_of_mem hy _).symm
    exact hwc.integrable_of_hasCompactSupport (compactSupport hK hwo)
  have hiD := hw D hd (fun z hz h => (hoff z hz h).1)
  have hiH := hw H hh (fun z hz h => (hoff z hz h).2)
  have hint (t : ℝ) :
      (∫ s, r t s ∂μ) = t * (∫ z, w D z) + t ^ 2 * (∫ z, w H z) := by
    rw [B.integrate i (r t) (hc t) ⟨L,hL,hsub,hzero t⟩]
    have he : e.target.indicator (fun z => B.rho i z * r t (e.symm z)) =
        fun z => t * w D z + t ^ 2 * w H z := by
      funext z
      by_cases hz : z ∈ e.target
      · simp only [w,Set.indicator_of_mem hz]
        rw [show r t (e.symm z) = _ from hchart t z hz]
        ring
      · simp [w,hz]
    change (∫ z, e.target.indicator (fun y => B.rho i y * r t (e.symm y)) z) = _
    rw [he,integral_add (hiD.const_mul t) (hiH.const_mul (t ^ 2)),
      integral_const_mul,integral_const_mul]
  have hpoly (a b : ℝ) :
      HasDerivAt (fun t => 2 * (t * a + t ^ 2 * b)) (2 * a) 0 := by
    simpa [Pi.add_def] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const a).add
        (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b)).const_mul 2)
  simp only [hint] at hcrit
  have hvan := (hpoly _ _).unique hcrit
  rw [← integral_indicator e.open_target.measurableSet]
  exact (mul_eq_zero.mp hvan).resolve_left (by norm_num)

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

/-! Proposition 5.27. Descent of the vector density obtained by raising
a smooth one-form and multiplying by the Riemannian volume density. -/
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

namespace ComplexFiberBundle.Geometry.Mabuchi.ChartCurrent

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
  {d : ℕ} (A : MetricAtlas d σ) (J : S → Rn d → (Rn d →L[ℝ] ℝ))

def flux : Current S d :=
  fun i a z => ∑ b, A.coefficient i a b z * J i z (axis b)

lemma act_flux (i s : S) (hi : s ∈ (A.c i).source) (u : S → ℝ) :
    A.act (flux A J) i u s =
      ∑ a, ∑ b, A.g i (A.c i s) a b *
        (fderiv ℝ (A.pull i u) (A.c i s) (axis a) * J i (A.c i s) (axis b)) := by
  have hr := (A.rho_pos i _ ((A.c i).map_source hi)).ne'
  simp only [MetricAtlas.act,Set.indicator_of_mem hi,MetricAtlas.rawAct,flux,
    MetricAtlas.coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  field_simp

/-- Smoothness and coordinate compatibility for the current of a covector. -/
theorem chartCurrent
    (hs : ∀ i z, z ∈ (A.c i).target → ∀ v, ContDiffAt ℝ ∞ (fun y => J i y v) z)
    (hc : ∀ i j s, s ∈ (A.c i).source → s ∈ (A.c j).source →
      ∀ v, J i (A.c i s) v =
        J j (A.c j s) (fderiv ℝ (A.tr i j) (A.c i s) v)) :
    A.SmoothCurrent (flux A J) ∧ A.Compatible (flux A J) := by
  constructor
  · intro i a z hz
    unfold flux
    apply cdSum
    intro b
    exact ((A.rho_smooth i z hz).mul (A.smooth i z hz a b)).mul (hs i z hz (axis b))
  · intro i j s hi hj u hu
    rw [act_flux A J i s hi u,act_flux A J j s hj u]
    let y := A.c j s
    let B : RealBil (Rn d) := (fderiv ℝ (A.pull j u) y).smulRight (J j y)
    refine Eq.trans ?_ (A.traceChange i j s hi hj B)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [A.pull_deriv hu i j s hi hj,hc i j s hi hj]
    rfl

end ComplexFiberBundle.Geometry.Mabuchi.ChartCurrent
end

/-! The fundamental lemma for a vector density in one coordinate chart.
The test is a compactly supported bump times the local divergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

namespace ComplexFiberBundle.Geometry.Mabuchi.ChartFundamentalLemma

variable {d : ℕ}

private lemma weakIBP {U : Set (Rn d)} (hU : IsOpen U) (J : Fin d → Rn d → ℝ)
    (hs : ∀ a x, x ∈ U → ContDiffAt ℝ ∞ (J a) x)
    {χ : Rn d → ℝ} (hsχ : ContDiff ℝ ∞ χ) {K : Set (Rn d)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hχ : Off K χ)
    (ht : (∫ x in U, ∑ a, fderiv ℝ χ x (axis a) * J a x) = 0) :
    (∫ x, χ x * ∑ a, fderiv ℝ (J a) x (axis a)) = 0 := by
  let w := fun a x => χ x * J a x
  have wo (a : Fin d) : Off K (w a) := fun x hx => by simp only [w,hχ x hx,zero_mul]
  have ws (a : Fin d) (x : Rn d) : ContDiffAt ℝ ∞ (w a) x := by
    by_cases hx : x ∈ U
    · exact hsχ.contDiffAt.mul (hs a x hx)
    · exact germSmooth contDiffAt_const (offGerm hK (wo a) (fun h => hx (hKU h)))
  let F := fun a x => fderiv ℝ (w a) x (axis a)
  have hf (a : Fin d) : Integrable (F a) volume ∧ (∫ x, F a x) = 0 :=
    integral_directional hK (wo a) (ws a) (axis a)
  have fi : Integrable (fun x => ∑ a, F a x) volume :=
    integrable_finsetSum _ (f := F) (fun a _ => (hf a).1)
  let W := fun x => χ x * ∑ a, fderiv ℝ (J a) x (axis a)
  have offW : Off K W := fun x hx => by simp only [W,hχ x hx,zero_mul]
  have cw : Continuous W := compactContinuous hK offW fun x hx =>
    hsχ.continuous.continuousAt.mul
      (cdSum (f := fun a x => fderiv ℝ (J a) x (axis a))
        (fun a => dirSmooth (hs a x (hKU hx)) (axis a))).continuousAt
  have wi := cw.integrable_of_hasCompactSupport (compactSupport hK offW) (μ := volume)
  have he : U.indicator (fun x => ∑ a, fderiv ℝ χ x (axis a) * J a x) =
      fun x => (∑ a, F a x) - W x := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have hw (a : Fin d) : F a x = fderiv ℝ χ x (axis a) * J a x +
          χ x * fderiv ℝ (J a) x (axis a) :=
        dirMul (hsχ.contDiffAt.differentiableAt (by simp))
          ((hs a x hx).differentiableAt (by simp)) (axis a)
      simp only [hw,Finset.sum_add_distrib,← Finset.mul_sum,W,add_sub_cancel_right]
    · have hn : x ∉ K := fun h => hx (hKU h)
      have hz (a : Fin d) : F a x = 0 := zeroDir (offGerm hK (wo a) hn) _
      simp [Set.indicator,hx,hz,offW x hn]
  rw [← integral_indicator hU.measurableSet, he, integral_sub fi wi,
    integralSumZero F hf,zero_sub,neg_eq_zero] at ht
  exact ht

/-- Compactly supported tests detect the pointwise divergence on each chart. -/
theorem chartFundamentalLemma {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {σ : Measure S} (B : MetricAtlas d σ) (i : S) (z : Rn d) (hz : z ∈ (B.c i).target)
    (J : Fin d → Rn d → ℝ)
    (hs : ∀ a x, x ∈ (B.c i).target → ContDiffAt ℝ ∞ (J a) x)
    (ht : ∀ χ : Rn d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ (B.c i).target →
      (∫ x in (B.c i).target, ∑ a, fderiv ℝ χ x (axis a) * J a x) = 0) :
    (∑ a, fderiv ℝ (J a) z (axis a)) = 0 := by
  let U := (B.c i).target
  have hU : IsOpen U := (B.c i).open_target
  let φ := fun x => ∑ a, fderiv ℝ (J a) x (axis a)
  have hφ (x : Rn d) (hx : x ∈ U) : ContDiffAt ℝ ∞ φ x :=
    cdSum (f := fun a x => fderiv ℝ (J a) x (axis a))
      (fun a => dirSmooth (hs a x hx) (axis a))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  let b : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let K := Metric.closedBall z r
  have hK : IsCompact K := isCompact_closedBall z r
  let χ := fun x => b x * φ x
  have hχ : Off K χ := by
    intro x hx
    have hb : b x = 0 := by
      by_contra h
      have hm : x ∈ Function.support b := h
      rw [b.support_eq] at hm
      exact hx (Metric.ball_subset_closedBall hm)
    exact mul_eq_zero_of_left hb _
  have hsχ : ContDiff ℝ ∞ χ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.mul (hφ x hx)
    · exact germSmooth contDiffAt_const (offGerm hK hχ (fun h => hx (hsub h)))
  have hχU : tsupport χ ⊆ U :=
    (tsupport_mul_subset_left (f := ⇑b) (g := φ)).trans (by rw [b.tsupport_eq]; exact hsub)
  have hw : (∫ x, χ x * φ x) = 0 :=
    weakIBP hU J hs hsχ hK hsub hχ (ht χ hsχ (compactSupport hK hχ) hχU)
  let W := fun x => χ x * φ x
  have offW : Off K W := fun x hx => mul_eq_zero_of_left (hχ x hx) _
  have cw : Continuous W := compactContinuous hK offW fun x hx =>
    hsχ.continuous.continuousAt.mul (hφ x (hsub hx)).continuousAt
  have pw : 0 ≤ W := by
    intro x
    change 0 ≤ b x * φ x * φ x
    rw [mul_assoc,← sq]
    exact mul_nonneg b.nonneg (sq_nonneg _)
  change φ z = 0
  by_contra hn
  have nz : W z ≠ 0 := by
    have hb : b z = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simpa only [W,χ,hb,one_mul] using mul_ne_zero hn hn
  exact (cw.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) (compactSupport hK offW) pw nz).ne' hw

end ComplexFiberBundle.Geometry.Mabuchi.ChartFundamentalLemma
end
