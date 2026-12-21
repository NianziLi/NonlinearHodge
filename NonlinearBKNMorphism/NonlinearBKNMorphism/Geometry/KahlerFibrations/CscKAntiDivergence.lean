import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTransition
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKTraceDivergence

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {om : Forms n Y}

private theorem ext_pull {g : Coord n → Coord n} {x : Coord n}
    (hg : ContDiffAt ℝ ∞ g x) {b : Coord n → Covector n} (hb : ContDiffAt ℝ ∞ b (g x))
    (v w : Coord n) :
    localExterior (fun z => (b (g z)).comp (fderiv ℝ g z)) x v w =
      localExterior b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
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

private theorem move_frame {A B : Bilinear n}
    (hpos : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v))
    (D : EndR n) (hJ : ∀ v, D (Complex.I • v) = Complex.I • D v)
    (hA : ∀ v w, A v w = B (D v) (D w))
    {e : Fin n → Coord n} (he : Adapted A e) : Adapted B (D ∘ e) := by
  have hi : Function.Injective D.toLinearMap := by
    intro v w hvw
    change D v = D w at hvw
    by_contra hn
    have hh := hpos (v-w) (sub_ne_zero.mpr hn)
    rw [hA, map_sub, hvw, sub_self, map_zero] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  have hs : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  refine ⟨fun i j => ?_, fun i j => ?_, fun x => ?_⟩
  · simpa only [hA, hJ, Function.comp_apply] using he.1 i j
  · simpa only [hA, Function.comp_apply] using he.2.1 i j
  · obtain ⟨v, hv⟩ := hs x
    change D v = x at hv
    obtain ⟨a,b,hv'⟩ := he.2.2 v
    refine ⟨a,b,?_⟩
    rw [← hv, hv', map_sum]
    simp only [map_add, map_smul, hJ, Function.comp_apply]

/-- Weighted divergence of two vector fields related by a holomorphic chart change. -/
theorem wdiv_change (ho : Kahler om) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    {U V : Coord n → Coord n} (hu : ContDiffAt ℝ ∞ U x) (hv : ContDiffAt ℝ ∞ V (g x))
    (hrel : ∀ᶠ z in 𝓝 x, fderiv ℝ g z (U z) = V (g z)) :
    wdiv (om c) U x = wdiv (om d) V (g x) := by
  let a := fun z => om c z (U z)
  let b := fun z => om d z (V z)
  have hb : ContDiffAt ℝ ∞ b (g x) :=
    ((ho.1 d).1.contDiffAt (d.openDom.mem_nhds hy)).clm_apply hv
  have hn := antiTransition_hol c d x g hx hy hg he
  have gs := contDiffAt_of_eventually_differentiableAt hn
  have ha : a =ᶠ[𝓝 x] fun z => (b (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [hn,he.eventually_nhds,hrel,c.openDom.mem_nhds hx,
      hg.continuousAt (d.openDom.mem_nhds hy)] with z hz hh hz' h1 h2
    apply ContinuousLinearMap.ext
    intro v
    change om c z (U z) v = om d (g z) (V (g z)) (fderiv ℝ g z v)
    rw [ho.2 c d z g h1 h2 hz hh,hz']
  have hp (v w : Coord n) : localExterior a x v w =
      localExterior b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
    unfold localExterior
    rw [ha.fderiv_eq]
    exact ext_pull gs hb v w
  obtain ⟨e,_,hf⟩ := smoothAdaptedChartFrame ho c
  have he' := move_frame ((ho.1 c).2.2 x hx).2.2.1 (fderiv ℝ g x)
    (antiTransition_linear hg) (ho.2 c d x g hx hy hg he) (hf x hx)
  have hdiag (p : Coord n → Covector n) (z v : Coord n) : localExterior p z v v = 0 := by
    rw [localExterior,altJet_apply,sub_self]
  rw [wdiv_trace ho c hx hu,wdiv_trace ho d hy hv,traceA,traceA,
    contraction_formula ho c hx _ (hdiag a x) (hf x hx),
    contraction_formula ho d hy _ (hdiag b (g x)) he']
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [antiTransition_linear hg,Function.comp_apply] using
      hp (e x i) (Complex.I • e x i)

private theorem antiSmooth {W : Coord n → Coord n} {x : Coord n}
    (hw : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun z => antiPart (fderiv ℝ W z)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have hJ : ContDiffAt ℝ ∞ (fun _ : Coord n => J n) x := contDiffAt_const
  exact (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (hd.add ((hJ.clm_comp hd).clm_comp hJ))

/-- Differentiating the moving input to an antilinear endomorphism contributes
zero real trace when the input depends holomorphically on the point. -/
private theorem freeze_input (A : Coord n → Bilinear n)
    {B : Coord n → EndR n} {F : Coord n → Coord n} {y : Coord n}
    (hb : ContDiffAt ℝ ∞ (fun z => antiPart (B z)) y) (hf : ContDiffAt ℝ ∞ F y)
    (hc : ∀ w, fderiv ℝ F y (Complex.I • w) = Complex.I • fderiv ℝ F y w) :
    wdiv A (fun z => antiPart (B z) (F z)) y =
      wdiv A (fun z => antiPart (B z) (F y)) y := by
  have b := (hb.differentiableAt (by simp)).hasFDerivAt
  have hf' := (b.clm_apply (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hc' := (b.clm_apply (hasFDerivAt_const (F y) y (𝕜 := ℝ))).fderiv
  have he : fderiv ℝ (fun z => antiPart (B z) (F z)) y =
      (antiPart (B y)).comp (fderiv ℝ F y) +
      fderiv ℝ (fun z => antiPart (B z) (F y)) y := by
    rw [hf',hc']
    ext w
    simp
  have hadd (L M : EndR n) : rTrace (L + M) = rTrace L + rTrace M := by
    simp only [rTrace,add_apply,map_add,Finset.sum_add_distrib]
  rw [wdiv,wdiv,he,hadd,trace_anti_comp hc,zero_add]

/-- Weighted divergence of the antilinear differential of a vector field is
a covector. -/
theorem anti_wdiv_change (ho : Kahler om) {W : Patch n Y → Coord n → Coord n}
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) (v : Coord n) :
    wdiv (om c) (fun z => antiPart (fderiv ℝ (W c) z) v) x =
      wdiv (om d) (fun z => antiPart (fderiv ℝ (W d) z) (fderiv ℝ g x v)) (g x) := by
  obtain ⟨r,hr⟩ := c.inverse
  let k := r ∘ d.param
  have hkx : k (g x) = x := by
    rw [show k (g x) = r (d.param (g x)) from rfl,← he.self_of_nhds]
    exact (hr x hx).1
  have hk : DifferentiableAt ℂ k (g x) := by
    have h := (hr x hx).2
    rw [he.self_of_nhds] at h
    exact mdifferentiableAt_iff_differentiableAt.mp (h.comp _ (d.hol _ hy))
  have hke : ∀ᶠ y in 𝓝 (g x), d.param y = c.param (k y) := by
    filter_upwards [(d.hol _ hy).continuousAt (c.openImage.mem_nhds
      (show d.param (g x) ∈ c.param '' c.dom from ⟨x,hx,he.self_of_nhds⟩))] with y hy'
    obtain ⟨z,hz,h⟩ := hy'
    change d.param y = c.param (r (d.param y))
    rw [← h,(hr z hz).1]
  have hn := antiTransition_hol c d x g hx hy hg he
  have hs := contDiffAt_of_eventually_differentiableAt hn
  have ks := contDiffAt_of_eventually_differentiableAt
    (antiTransition_hol d c (g x) k hy (hkx.symm ▸ hx) hk hke)
  let F := fun y => fderiv ℝ g (k y) v
  have hf : F (g x) = fderiv ℝ g x v := by simp only [F,hkx]
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) (k (g x)) := by
    rw [hkx]
    exact hs.fderiv_right (by simp)
  have hfs : ContDiffAt ℝ ∞ F (g x) :=
    (hd.comp _ ks).clm_apply contDiffAt_const
  have hfc (w : Coord n) : fderiv ℝ F (g x) (Complex.I • w) =
      Complex.I • fderiv ℝ F (g x) w := by
    have h := (((hd.differentiableAt (by simp)).hasFDerivAt.comp _
      (hk.restrictScalars ℝ).hasFDerivAt).clm_apply (hasFDerivAt_const v (g x) (𝕜 := ℝ))).fderiv
    change fderiv ℝ (fun z => ((fderiv ℝ g) ∘ k) z v) (g x) _ =
      Complex.I • fderiv ℝ (fun z => ((fderiv ℝ g) ∘ k) z v) (g x) _
    rw [h]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
      zero_apply,map_zero,zero_add,hkx,antiTransition_linear hk,
      antiTransition_hess hn]
  have hc := antiSmooth ((hw c).contDiffAt (c.openDom.mem_nhds hx))
  have hh := antiSmooth ((hw d).contDiffAt (d.openDom.mem_nhds hy))
  have hfr := freeze_input (om d) (B := fderiv ℝ (W d)) hh hfs hfc
  rw [hf] at hfr
  refine Eq.trans (wdiv_change ho c d x g hx hy hg he
    (hc.clm_apply contDiffAt_const) (hh.clm_apply hfs) ?_) hfr
  filter_upwards [hn,he.eventually_nhds,c.openDom.mem_nhds hx,
    hg.continuousAt (d.openDom.mem_nhds hy)] with z hz hz' h1 h2
  have hkz : k (g z) = z := by
    change r (d.param (g z)) = z
    rw [← hz'.self_of_nhds,(hr z h1).1]
  have hfz : F (g z) = fderiv ℝ g z v := by simp only [F,hkz]
  rw [hfz]
  exact antiPart_change hl hw c d z g h1 h2 hz hz' v

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
