import NonlinearBKNMorphism.Analysis.ChernLu.ProjectionCurvature
import NonlinearBKNMorphism.Analysis.ChernLu.NativeEnergy

/-!
# Relative Bochner identity and gap for a holomorphic submersion

Use only a holomorphic section, the smooth complex-linear splitting and
the two Hermitian metrics. The graph, its frame changes and the induced
Chern connection are constructed. The energy, horizontal conclusion and
volume are evaluated in the original geometry.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Vanishing.Vector Bochner MeasureTheory
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 600000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X] [IsManifold 𝓘(ℂ,W) 1 X]
    {f : X → M} {s : M → X}

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)

variable (m : VerticalMetric E W f) (H : X → E →L[ℂ] W)
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) (hs : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,W) s)
    (hr : Function.RightInverse s f) (hL : Split f H)
    (dim : Module.finrank ℂ V = Module.finrank ℂ W - Module.finrank ℂ E)
    (hm : OnProducts W f (pairTest (V := V) m)) (hH : OnProducts W f (liftTest (V := V) H))

include hf hs hr hL dim hm hH

/-- Local data, also for noncompact manifolds. -/
theorem submersion_data :
    let ε := evaluate m
    ∃ U : Windows M, letI := U.charts E
                     ∃ (C : Slices E W V f s) (n : VerticalMetric E W f),
                       evaluate n = ε ∧ C.SmoothMetric n ∧ C.SmoothLift H := by
  have onto (t : X) : Function.Surjective (mfderiv IW IE f t) := fun v => ⟨H t v,hL t v⟩
  obtain ⟨U,hC⟩ := slices_of_submersion hf hs hr onto dim
  obtain ⟨C⟩ := hC
  obtain ⟨n,hn⟩ := restrict_metric U hf m
  exact ⟨U,C,n,hn,restrict_pair U m hm C n hn,restrict_lift U H hH C⟩

variable (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Proposition 3.14 and Corollary 3.15. The witnesses are projection
charts and the identical vertical pairing in those charts. -/
theorem submersion_estimates :
    let ε := evaluate m
    let ν := wedgeVolume Ω hΩ
    let e := sectionEnergy Ω hΩ m H s
    let du := fun p (v : E) => (mfderiv IE IW s p v : W)
    let hol := OnProducts W f (holTest (V := V) H)
    let neg := OnProducts W f (signTest (V := V) m)
    let cl := Subfibrations.ClosedTwo Ω
    let lower := BaseBound Ω hΩ
    ∃ U : Windows M,
      let Ω₁ := U.form E Ω
      let h₁ := U.hermitian E hΩ
      let M₁ := U.manifold E
      letI := U.charts E
      letI : IsManifold IE 1 M := M₁
      ∃ (C : Slices E W V f s) (n : VerticalMetric E W f) (g : Graph E M V) (hg : g.Compatible),
        evaluate n = ε ∧ g.φ = C.φ ∧ g.H = C.coeff H ∧
        (∀ p, g.domain p = (C.e p).target) ∧
        (∀ p, (g.metric p).pair = C.pair n p) ∧
        g.energy Ω₁ h₁ = e ∧
        let A := hg.realization Ω₁ h₁
        (((∫ p, g.defect Ω₁ h₁ p ∂ν : ℝ) : ℂ) =
          ((∫ p, (A p).primeNorm ∂ν : ℝ) : ℂ) +
          (1/2 : ℂ) * ((∫ p, (A p).total ∂ν : ℝ) : ℂ) +
          ∫ p, inner ℂ (Frame.torsionOperator Ω₁ h₁ A p)
            (g.alpha Ω₁ h₁ p (chartAt E p p)) ∂ν) ∧
        (cl → ∀ μ : ℝ, 0 < μ → lower μ → neg →
          ((∫ p, (A p).primeNorm ∂ν) + (μ/2) * (∫ p, e p ∂ν) ≤
            ∫ p, g.defect Ω₁ h₁ p ∂ν) ∧
          (hol → ∀ p v, du p v = H (s p) v)) := by
  obtain ⟨U,C,n,hn,hm',hH'⟩ := submersion_data m H hf hs hr hL dim hm hH
  have hf' := restrict_map U hf
  have hs' := restrict_section U hs
  have hl' := restrict_split U hf hL
  have hd := restrict_deriv U hs
  have hhol := restrict_hol (s := s) (f := f) (V := V) U H
  have hneg := restrict_sign (s := s) (V := V) U m
  have hcl := restrict_closed U Ω
  have hlb := fun μ => restrict_lower Ω hΩ U (μ := μ)
  have he := restrict_energy Ω hΩ U m H hs n hn
  have hv := U.volume Ω hΩ
  let Ω₁ := U.form E Ω
  have h₁ := U.hermitian E hΩ
  have M₁ := U.manifold E
  let _ := U.charts E
  let _ : IsManifold IE 1 M := M₁
  let g := C.graphData n H hf' hs' hr hm' hH'
  have hg : g.Compatible := C.compatible n hf' hs' hr H hm' hH' hl'
  have hge := (funext (C.energy_eq Ω₁ h₁ n hf' hs' hr H hm' hH' hl')).trans he
  refine ⟨U,C,n,g,hg,hn,rfl,rfl,fun _ => rfl,fun _ => rfl,hge,?_,?_⟩
  · have h := hg.integrated Ω₁ h₁
    rw [hv] at h
    exact h
  intro hc μ hμ hb hsign
  have hvg := hneg hsign C n hn g (fun _ => rfl) (fun _ => rfl)
  have h := C.gap n hf' hs' hr H hm' hH' hl' Ω₁ h₁ (hcl hc) hμ (hlb μ hb) hvg
  rw [hv,hge] at h
  refine ⟨h.1,fun hho p v => ?_⟩
  exact (congrFun (congrFun hd p) v).symm.trans (h.2 (hhol hho C) p v)

omit hH in
/-- For a holomorphic horizontal splitting no separate regularity
assumption is needed. The equality holds in the original tangent spaces. -/
theorem submersion_horizontal (hhol : OnProducts W f (holTest (V := V) H))
    (hd : Subfibrations.ClosedTwo Ω) {μ : ℝ} (hμ : 0 < μ)
    (hb : BaseBound Ω hΩ μ) (hv : OnProducts W f (signTest (V := V) m)) :
    ∀ p (v : E), mfderiv IE IW s p v = H (s p) v := by
  have hreg : OnProducts W f (liftTest (V := V) H) := by
    intro p e he hp
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
      e.open_target (hhol p e he hp)).restrict_scalars ℝ
  obtain ⟨_,_,_,_,_,-,-,-,-,-,-,-,hgap⟩ :=
    submersion_estimates m H hf hs hr hL dim hm hreg Ω hΩ
  exact (hgap hd μ hμ hb hv).2 hhol

end NonlinearBKNMorphism.ChernLu.HomChart
