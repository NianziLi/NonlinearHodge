import NonlinearBKNMorphism.Analysis.ChernLu.SubmersionFormula

/-!
# The pointwise relative Bochner identity

No compactness or Borel hypotheses are imposed. Both the Laplacian
and the energy on the left refer to the original manifold.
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


/-- The pullback of the extension representative vanishes. The
antiholomorphic slot is evaluated on the actual graph differential. -/
def zeroTest (H : X → E →L[ℂ] W) (s : M → X) (p : M)
    (e : OpenPartialHomeomorph X (E × V)) : Prop :=
  let φ := fun x => (e (s ((chartAt E p).symm x))).2
  ∀ x ∈ (chartAt E p).target, s ((chartAt E p).symm x) ∈ e.source →
    ∀ w v, dbar (fun z => coordinates H p e z w) (x,φ x) (v,fderiv ℂ φ x v) = 0

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [IsManifold IE 1 M] [IsManifold IW 1 X] in
theorem restrict_zeroTest (U : Windows M)
    (hz : OnProducts W f (zeroTest (V := V) H s)) :
    letI := U.charts E
    ∀ C : Slices E W V f s, ∀ p x, x ∈ (chartAt E p).target → ∀ w v,
      dbar (fun z => C.coeff H p z w) (C.graph p x) (v,fderiv ℂ (C.φ p) x v) = 0 := by
  have hh := hz.test (s := s) U
  have he := restrict_coordinates (V := V) U H
  let _ := U.charts E
  intro C p x hx w v
  have ht := (chartAt E p).map_target hx
  change dbar (fun z => coordinates H p (C.e p) z w) _ _ = 0
  rw [he p (C.e p)]
  exact hh C p x hx.1 (C.image p _ ht) w v

include hf hs hr hL dim hm hH

variable (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

/-- Differential and Laplacian statements of Proposition 3.14. -/
theorem submersion_pointwise :
    let ε := evaluate m
    let e := sectionEnergy Ω hΩ m H s
    let Δ := Schwarz.laplacian (unitaryFrame Ω hΩ) e
    let zero := OnProducts W f (zeroTest (V := V) H s)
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
        (∀ p x, x ∈ (chartAt E p).target → ∀ v,
          dbar (g.columns Ω₁ h₁ p) x v = -pulledDefect (g.φ p) (g.Γ Ω₁ h₁ p) x v) ∧
        let A := hg.realization Ω₁ h₁
        (zero → ∀ p, (A p).Holomorphic ∧
          Δ p = 2 * (A p).grad + (A p).base + (A p).target) := by
  obtain ⟨U,C,n,hn,hm',hH'⟩ := submersion_data m H hf hs hr hL dim hm hH
  have hf' := restrict_map U hf
  have hs' := restrict_section U hs
  have hl' := restrict_split U hf hL
  have hz' := restrict_zeroTest (f := f) (s := s) (V := V) H U
  have he := restrict_energy Ω hΩ U m H hs n hn
  let Ω₁ := U.form E Ω
  have h₁ := U.hermitian E hΩ
  have M₁ := U.manifold E
  let _ := U.charts E
  let _ : IsManifold IE 1 M := M₁
  let g := C.graphData n H hf' hs' hr hm' hH'
  have hg : g.Compatible := C.compatible n hf' hs' hr H hm' hH' hl'
  have hge := (funext (C.energy_eq Ω₁ h₁ n hf' hs' hr H hm' hH' hl')).trans he
  refine ⟨U,C,n,g,hg,hn,rfl,rfl,fun _ => rfl,fun _ => rfl,hge,?_,?_⟩
  · exact fun p x hx v => g.extension Ω₁ h₁ p hx v
  intro _ hz p
  have hu (q : M) (x : E) (hx : x ∈ (chartAt E q).target) (v : E) :
      pulledDefect (g.φ q) (g.Γ Ω₁ h₁ q) x v = 0 := by
    ext j
    exact hz' hz C q x hx (unitaryFrame Ω₁ h₁ q j) v
  constructor
  · apply ((hg.charts Ω₁ h₁).graphGauge p).gauge.holomorphic_of_zero
    intro i
    filter_upwards [in_target p] with x hx using hu p x hx _
  have h := hg.bochner Ω₁ h₁ hu p
  rw [show g.energy Ω₁ h₁ = _ from hge] at h
  exact h

end NonlinearBKNMorphism.ChernLu.HomChart
