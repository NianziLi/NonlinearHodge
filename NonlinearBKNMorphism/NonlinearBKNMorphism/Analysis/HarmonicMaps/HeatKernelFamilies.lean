import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBoundedComposition
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientTranslation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNormalizedDefect
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatWeightedOperator

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

namespace SmoothBoundedFamily
variable {S : Type*} [TopologicalSpace S] {E F A G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : A → S → E} {v : A → S → F}

theorem fixed (g : S → E) (hg : Continuous g) {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    SmoothBoundedFamily (fun _ : A => g) :=
  ⟨fun _ => BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC,
    contDiff_const,fun _ _ => rfl⟩

theorem fixedValue (e : E) : SmoothBoundedFamily (fun _ : A => fun _ : S => e) :=
  fixed _ continuous_const (C:=‖e‖) (fun _ => le_rfl)

theorem pair (hu : SmoothBoundedFamily u) (hv : SmoothBoundedFamily v) :
    SmoothBoundedFamily (fun a p => (u a p,v a p)) := by
  obtain ⟨U,hU,h₁⟩ := hu
  obtain ⟨V,hV,h₂⟩ := hv
  refine ⟨fun a => fieldPair (U a,V a),(fieldPair (X:=S) (E:=E) (F:=F)).contDiff.comp (hU.prodMk hV),?_⟩
  intro a p
  rw [fieldPair_apply,h₁,h₂]

theorem map [FiniteDimensional ℝ E] (hu : SmoothBoundedFamily u) (f : E → F)
    (hf : ContDiff ℝ ∞ f) : SmoothBoundedFamily (fun a p => f (u a p)) := by
  obtain ⟨U,hU,h₁⟩ := hu
  refine ⟨fun a => fieldComposition f hf.continuous (U a),
    (fieldComposition_smooth f hf).comp hU,?_⟩
  intro a p
  rw [fieldComposition_apply,h₁]

theorem binary [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hu : SmoothBoundedFamily u) (hv : SmoothBoundedFamily v) (f : E → F → G)
    (hf : ContDiff ℝ ∞ (fun p : E × F => f p.1 p.2)) :
    SmoothBoundedFamily (fun a p => f (u a p) (v a p)) :=
  (hu.pair hv).map _ hf

theorem product {f g : A → S → ℝ} (hf : SmoothBoundedFamily f) (hg : SmoothBoundedFamily g) :
    SmoothBoundedFamily (fun a p => f a p * g a p) :=
  hf.binary hg (· * ·) (contDiff_fst.mul contDiff_snd)

theorem linApply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : A → S → E →L[ℝ] F} (hf : SmoothBoundedFamily f) (hu : SmoothBoundedFamily u) :
    SmoothBoundedFamily (fun a p => f a p (u a p)) :=
  hf.binary hu (fun L x => L x) (contDiff_fst.clm_apply contDiff_snd)

theorem power {f : A → S → ℝ} (hf : SmoothBoundedFamily f) (n : ℕ) :
    SmoothBoundedFamily (fun a p => (f a p)^n) :=
  hf.map (fun t => t^n) (contDiff_id.pow n)

theorem add {f g : A → S → E} (hf : SmoothBoundedFamily f) (hg : SmoothBoundedFamily g) :
    SmoothBoundedFamily (fun a p => f a p + g a p) := by
  obtain ⟨U,hU,h₁⟩ := hf
  obtain ⟨V,hV,h₂⟩ := hg
  exact ⟨U+V,hU.add hV,fun a p => congrArg₂ (·+·) (h₁ a p) (h₂ a p)⟩

theorem sub {f g : A → S → E} (hf : SmoothBoundedFamily f) (hg : SmoothBoundedFamily g) :
    SmoothBoundedFamily (fun a p => f a p - g a p) := by
  obtain ⟨U,hU,h₁⟩ := hf
  obtain ⟨V,hV,h₂⟩ := hg
  exact ⟨U-V,hU.sub hV,fun a p => congrArg₂ (·-·) (h₁ a p) (h₂ a p)⟩

theorem sum {ι : Type*} [Fintype ι] (f : ι → A → S → E)
    (hf : ∀ i, SmoothBoundedFamily (f i)) :
    SmoothBoundedFamily (fun a p => ∑ i, f i a p) := by
  choose U hU h₁ using hf
  refine ⟨fun a => ∑ i, U i a,ContDiff.sum (f:=U) (fun i _ => hU i),?_⟩
  intro a p
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => h₁ i a p

end SmoothBoundedFamily


section Normalization
variable {S : Type*} [TopologicalSpace S] {E A : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} [Fintype ι]

namespace SmoothBoundedFamily

theorem ip {u v : A → S → E} (hu : SmoothBoundedFamily u) (hv : SmoothBoundedFamily v) :
    SmoothBoundedFamily (fun a p => inner ℝ (u a p) (v a p)) :=
  hu.binary hv (inner ℝ) (contDiff_fst.inner ℝ contDiff_snd)

theorem normTerm {τ : A → S → ℝ} {v u w : A → S → E}
    (ht : SmoothBoundedFamily τ) (hv : SmoothBoundedFamily v)
    (hu : SmoothBoundedFamily u) (hw : SmoothBoundedFamily w) :
    SmoothBoundedFamily (fun a p => normalizedBilinear (τ a p) (v a p) (u a p) (w a p)) := by
  have h₁ := (ht.product (hv.ip hu)).product (hv.ip hw)
  have h₂ := (ht.power 3).product (hu.ip hw)
  exact (h₁.map (fun r => r/4) (contDiff_id.div_const _)).sub
    (h₂.map (fun r => r/2) (contDiff_id.div_const _))

theorem normalized {P : A → S → E →L[ℝ] E} {τ : A → S → ℝ} {q : A → S → E}
    {L : ℝ} (hL : 1 ≤ L) (hP : SmoothBoundedFamily P) (ht : SmoothBoundedFamily τ)
    (hq : SmoothBoundedFamily q)
    (hle : ∀ a p, ‖q a p‖ ≤ L * ‖P a p (q a p)‖)
    (heq : ∀ a p, τ a p + ‖q a p‖ = 1) :
    SmoothBoundedFamily (fun a p => amplitude (2*L) (P a p) (τ a p) (q a p)) := by
  obtain ⟨f,hf,h⟩ := amplitude_global (E:=E) hL
  have hu := (hP.pair (ht.pair hq)).map f hf
  have he : (fun a p => f (P a p,τ a p,q a p)) =
      fun a p => amplitude (2*L) (P a p) (τ a p) (q a p) :=
    funext fun a => funext fun p => h _ _ _ (hle a p) (heq a p)
  rw [← he]
  exact hu

theorem residual (e : OrthonormalBasis ι ℝ E) (D : ℝ)
    {P X Δ : A → S → E →L[ℝ] E} {τ J : A → S → ℝ} {q b : A → S → E}
    (hP : SmoothBoundedFamily P) (ht : SmoothBoundedFamily τ) (hq : SmoothBoundedFamily q)
    (hX : SmoothBoundedFamily X) (hΔ : SmoothBoundedFamily Δ)
    (hJ : SmoothBoundedFamily J) (hb : SmoothBoundedFamily b)
    (hH : SmoothBoundedFamily (fun a p => amplitude D (P a p) (τ a p) (q a p))) :
    SmoothBoundedFamily (fun a p =>
      normalizedDefect e D (P a p) (τ a p) (q a p) (X a p) (Δ a p) (J a p) (b a p)) := by
  have hv := hP.linApply hq
  have h₁ := ((ht.power 3).product (hv.ip (hP.linApply hb))).map
    (fun r => r/2) (contDiff_id.div_const _)
  have h₂ := (hJ.product (fixedValue (D ^ Module.finrank ℝ E))).product hH
  let U := fun i a p => normalizedBilinear (τ a p) (P a p (q a p))
    (P a p (Δ a p (e i))) (P a p (X a p (e i))) +
      normalizedBilinear (τ a p) (P a p (q a p)) (e i) (P a p (Δ a p (e i)))
  have hU (i : ι) : SmoothBoundedFamily (U i) := by
    have he := fixedValue (S:=S) (A:=A) (e i)
    have hd := hP.linApply (hΔ.linApply he)
    exact (ht.normTerm hv hd (hP.linApply (hX.linApply he))).add (ht.normTerm hv he hd)
  exact h₂.product (h₁.sub (sum U hU))

omit [FiniteDimensional ℝ E] in
theorem valueCoeff (D : ℝ)
    {P : A → S → E →L[ℝ] E} {τ J : A → S → ℝ} {q : A → S → E}
    (ht : SmoothBoundedFamily τ) (hJ : SmoothBoundedFamily J)
    (hH : SmoothBoundedFamily (fun a p => amplitude D (P a p) (τ a p) (q a p))) :
    SmoothBoundedFamily (fun a p => normalizedKernel D (P a p) (τ a p) (q a p) (J a p)) :=
  ((hJ.product (fixedValue (D ^ Module.finrank ℝ E))).product hH).product (ht.power 4)

theorem gradientCoeff (D : ℝ)
    {P : A → S → E →L[ℝ] E} {τ J : A → S → ℝ} {q : A → S → E}
    (hP : SmoothBoundedFamily P) (ht : SmoothBoundedFamily τ)
    (hq : SmoothBoundedFamily q) (hJ : SmoothBoundedFamily J)
    (hH : SmoothBoundedFamily (fun a p => amplitude D (P a p) (τ a p) (q a p))) :
    SmoothBoundedFamily (fun a p => normalizedGradient D (P a p) (τ a p) (q a p) (J a p)) := by
  have h₁ := (((hJ.product (fixedValue (D ^ Module.finrank ℝ E))).product hH).product
    (ht.power 3)).map (fun r => -(r/2)) (contDiff_id.div_const _).neg
  have h₂ := (hP.linApply hq).map (innerSL ℝ) (innerSL ℝ).contDiff
  have h₃ := h₂.binary hP (fun f g => f.comp g) (contDiff_fst.clm_comp contDiff_snd)
  exact h₁.binary h₃ (fun c f => c • f) (contDiff_fst.smul contDiff_snd)

end SmoothBoundedFamily
end Normalization
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
