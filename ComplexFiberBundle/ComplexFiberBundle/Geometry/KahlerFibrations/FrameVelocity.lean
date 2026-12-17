import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionTangent
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "Z" => Coord n
local notation "C" => complexFrame G

variable {X : ComplexManifold.{0}} {κ : Type*} {H : TotalLineAtlas X κ}
  {F : Y → X.carrier} {m r : ι → κ → Y → ℂ}
  {W : ↥(holFields (Coord n) Y)}
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open FiberCalculus

namespace FrameVelocity

/-- Subtract the logarithmic derivative of the fixed fiber isomorphism. -/
def speed (W : holFields Z Y) (m r : ι → κ → Y → ℂ) (i : ι) (k : κ) (y : Y) :=
  r i k y - tangentD ℝ Z ℂ (m i k) y (W.val y) / m i k y

omit [BorelSpace Y] in
theorem scalar_field {f : Y → ℂ} {c : Patch n Y} {x : Z} (hx : x ∈ c.dom)
    (hf : DifferentiableAt ℂ (f ∘ c.param) x) :
    tangentD ℝ Z ℂ f (c.param x) (W.val (c.param x)) =
      fderiv ℂ (f ∘ c.param) x (patchField W c x) := by
  have hy : c.param x ∈ chartSet c := ⟨x,hx,rfl⟩
  have hd : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f (c.param x) := by
    have hh : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (f ∘ c.param) (reader c (c.param x)) := by
      rw [read_param_c c hx]
      exact mdifferentiableAt_iff_differentiableAt.mpr hf
    apply (hh.comp _ (readSpec c hy).2.2).congr_of_eventuallyEq
    filter_upwards [c.openImage.mem_nhds hy] with y h
    exact congrArg f (readSpec c h).2.1.symm
  have he := Axes.chain (g := f) (f := c.param) (realTangent hd).1
    (realTangent (c.hol x hx)).1 (patchField W c x)
  rw [patchField_tangent W c x hx] at he
  have hr : tangentD ℝ Z ℂ (f ∘ c.param) x = (fderiv ℂ (f ∘ c.param) x).restrictScalars ℝ := by
    unfold tangentD
    rw [mfderiv_eq_fderiv]
    exact (hf.hasFDerivAt.restrictScalars ℝ).fderiv

  rw [he,hr]
  rfl

theorem algebra {a b l t p q v h d e : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (he : b * l = t * a) (hv : q * l + b * v = h * a + t * p)
    (hc : e - d = h / t) : v = (e - q / b - (d - p / a)) * l := by
  apply mul_left_cancel₀ hb
  have h1 : b * l * (e - d) = h * a := by
    rw [he,hc,mul_comm t a,mul_assoc,mul_div_cancel₀ _ ht,mul_comm]
  have hp := mul_div_cancel₀ p ha
  have hq := mul_div_cancel₀ q hb
  linear_combination hv - h1 - (p / a) * he - t * hp + l * hq

variable (hhol : MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,X.model) F)
    (hm : LiftMultipliers H L F m)
    (hr : ∀ i k y, y ∈ L.U i → F y ∈ H.U k →
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ℂ) (r i k) y)
    (hchange : ∀ i k i' k' y, y ∈ L.U i → F y ∈ H.U k → y ∈ L.U i' → F y ∈ H.U k' →
      r i' k' y - r i k y = tangentD ℝ (Coord n) ℂ (H.τ k k' ∘ F) y (W.val y) /
        H.τ k k' (F y))

include hhol hm hr in
omit [BorelSpace Y] in
theorem speed_hol [CompactSpace Y] [T2Space Y] (W : holFields Z Y)
    {c : Patch n Y} {x : Z} {i : ι} {k : κ} (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hk : F (c.param x) ∈ H.U k) :
    ContDiffAt ℂ ∞ (speed W m r i k ∘ c.param) x := by
  have hc := (c.hol x hx).continuousAt
  have hd := (hhol _).continuousAt.comp hc
  have hn : ∀ᶠ z in 𝓝 x, z ∈ c.dom ∧ c.param z ∈ L.U i ∧ F (c.param z) ∈ H.U k := by
    filter_upwards [c.openDom.mem_nhds hx,hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi),
      hd.preimage_mem_nhds ((H.isOpen k).mem_nhds hk)] with z hz hi' hk'
    exact ⟨hz,hi',hk'⟩
  have ha : ContDiffAt ℂ ∞ (r i k ∘ c.param) x := by
    obtain ⟨D,hD,hopen,hxD⟩ := mem_nhds_iff.mp hn
    have dh : DifferentiableOn ℂ (r i k ∘ c.param) D := by
      intro z hz
      have hh := (hr i k _ (hD hz).2.1 (hD hz).2.2).comp z (c.hol z (hD hz).1)
      exact (mdifferentiableAt_iff_differentiableAt.mp hh).differentiableWithinAt
    exact (differentiableOn_contDiffOn_complex hopen dh).contDiffAt (hopen.mem_nhds hxD)
  obtain ⟨P,hP⟩ := compactHolomorphicFlow W
  have dw : ContDiffAt ℂ ∞ (patchField W c) x := by
    rw [← hP]
    exact (P.hol c).contDiffAt (c.openDom.mem_nhds hx)
  have hf := hm.hol i k c x hx hi hk
  have hu := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply dw).div hf (hm.nz i k _ hi hk)
  apply (ha.sub hu).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  have dz := (hm.hol i k c z hz.1 hz.2.1 hz.2.2).differentiableAt (by simp)
  change r i k (c.param z) - tangentD ℝ Z ℂ (m i k) _ _ / _ = _
  rw [scalar_field hz.1 dz]
  rfl

include hhol hm hchange in
omit [BorelSpace Y] in
theorem speed_change (i i' : ι) (k k' : κ) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hi' : c.param x ∈ L.U i')
    (hk : F (c.param x) ∈ H.U k) (hk' : F (c.param x) ∈ H.U k') :
    fderiv ℂ (L.τ i i' ∘ c.param) x (patchField W c x) =
      (speed W m r i' k' (c.param x) - speed W m r i k (c.param x)) *
        L.τ i i' (c.param x) := by
  have hd := (H.hol k k' _ hk hk').mdifferentiableAt (by simp)
  have hg : DifferentiableAt ℂ (H.τ k k' ∘ F ∘ c.param) x :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp x ((hhol _).comp x (c.hol _ hx)))
  have ha := (hm.hol i k c x hx hi hk).differentiableAt (by simp)
  have hb := (hm.hol i' k' c x hx hi' hk').differentiableAt (by simp)
  have hl := (L.hol i i' c x hx hi hi').differentiableAt (by simp)
  have he := hm.compat i k i' k' _ hi hk hi' hk'
  have hw := hchange i k i' k' _ hi hk hi' hk'
  unfold speed
  apply algebra (hm.nz i k _ hi hk) (hm.nz i' k' _ hi' hk') (H.nonzero k k' _ hk hk') he _ hw
  rw [scalar_field hx hb,scalar_field hx ha,scalar_field (f := H.τ k k' ∘ F) hx hg]
  have heq : (fun z => (m i' k' ∘ c.param) z * (L.τ i i' ∘ c.param) z) =ᶠ[𝓝 x]
      fun z => (H.τ k k' ∘ F ∘ c.param) z * (m i k ∘ c.param) z := by
    have hc := (c.hol x hx).continuousAt
    have hd' := (hhol _).continuousAt.comp hc
    filter_upwards [hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi),
      hc.preimage_mem_nhds ((L.isOpen i').mem_nhds hi'),
      hd'.preimage_mem_nhds ((H.isOpen k).mem_nhds hk),
      hd'.preimage_mem_nhds ((H.isOpen k').mem_nhds hk')] with z ha₁ ha₂ hb₁ hb₂
    exact hm.compat _ _ _ _ _ ha₁ hb₁ ha₂ hb₂
  have hD := heq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_mul hb hl,fderiv_fun_mul hg ha] at hD
  have h := DFunLike.congr_fun hD (patchField W c x)
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply] at h
  simp only [Function.comp_assoc]
  linear_combination h

include hhol hm hr hchange in
omit [BorelSpace Y] in
theorem linearLift [CompactSpace Y] [T2Space Y] : ∃ b : ι → Y → ℂ, LinearLift L W b := by
  choose a ha using fun y => H.cover (F y)
  let b : ι → Y → ℂ := fun i y => speed W m r i (a y) y
  have same (i : ι) (k : κ) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom)
      (hi : c.param x ∈ L.U i) (hk : F (c.param x) ∈ H.U k) :
      b i (c.param x) = speed W m r i k (c.param x) := by
    have h1 := speed_change hhol hm hchange i i k (a (c.param x)) c x hx hi hi hk (ha _)
    have h0 := speed_change hhol hm hchange i i k k c x hx hi hi hk hk
    rw [sub_self,zero_mul] at h0
    rw [h0] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right (L.nonzero i i _ hi hi))
  refine ⟨b,⟨?_,?_⟩⟩
  · intro i c x hx hi
    let k := a (c.param x)
    have hk := ha (c.param x)
    apply (speed_hol hhol hm hr W hx hi hk).congr_of_eventuallyEq
    have hc := (c.hol x hx).continuousAt
    have hd := (hhol _).continuousAt.comp hc
    filter_upwards [c.openDom.mem_nhds hx,hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi),
      hd.preimage_mem_nhds ((H.isOpen k).mem_nhds hk)] with z hz hi' hk'
    exact same i k c z hz hi' hk'
  · intro i j' c x hx hi hj'
    exact speed_change hhol hm hchange i j' (a (c.param x)) (a (c.param x))
      c x hx hi hj' (ha _) (ha _)

end FrameVelocity

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
