import ComplexFiberBundle.Geometry.KahlerFibrations.LiftableCoordinates
import ComplexFiberBundle.Geometry.KahlerFibrations.LocalComplexLieAtlas

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n

namespace LieCoordinates

variable {d : ℕ}


variable [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

local instance lawTopology : TopologicalSpace (polarizedGroup L) := naturalTopology
local instance lawGroupTopology : IsTopologicalGroup (polarizedGroup L) := groupTopology

variable (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    {F : (Fin d → ℂ) → polarizedGroup L}

local notation "H" => polarizedGroup L


variable {e : OpenPartialHomeomorph (polarizedGroup L) (Fin d → ℂ)}
    {r : (Fin d → Coord n) → (Fin d → ℂ)}
    (ef : ∀ g, e g = r (obs x g))
    (hr : ∀ᶠ z in 𝓝 (obs x (1:polarizedGroup L)), DifferentiableAt ℂ r z)

include ef hr in
theorem holRead {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V → polarizedGroup L) {v : V}
    (ht : Tendsto a (𝓝 v) (𝓝 1))
    (ha : ∀ᶠ z in 𝓝 v, ∀ y, MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,Z)
      (fun t => (a t).val.e y) z) :
    ∀ᶠ z in 𝓝 v, DifferentiableAt ℂ (fun t => e (a t)) z := by
  have ho := (observeContinuous (L := L) x).self_of_nhds.tendsto
  filter_upwards [ht.eventually (observeInside (L := L) x),
    (ho.comp ht).eventually hr,ha] with z hz hd h
  have hu : DifferentiableAt ℂ (fun t => obs x (a t)) z := by
    apply differentiableAt_pi.mpr
    intro i
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,Z)) (x i)).mdifferentiableAt (hz i)).comp
        (f := fun t => (a t).val.e (x i)) z (h _))
  exact (hd.comp z hu).congr_of_eventuallyEq (Eventually.of_forall fun t => ef _)

include ef hr in
theorem laws (h₀ : F 0 = 1) (hF : RegularMotion F)
    (hI : RegularMotion (fun p => (F p)⁻¹))
    (es : ∀ p, e.symm p = (F p)⁻¹) :
    (∀ᶠ p : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (0,0),
      DifferentiableAt ℂ (fun t => e (e.symm t.1 * e.symm t.2)) p) ∧
    (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ (fun t => e (e.symm t)⁻¹) z) ∧
    ∀ g : H, ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      DifferentiableAt ℂ (fun t => e (g * e.symm t * g⁻¹)) z := by
  let a := fun p => (F p)⁻¹
  have h : Tendsto F (𝓝 0) (𝓝 1) := by
    simpa only [h₀] using (regular_continuous hF).self_of_nhds.tendsto
  have t : Tendsto a (𝓝 0) (𝓝 1) := by simpa only [inv_one] using h.inv
  have e' : ⇑e.symm = a := funext es
  rw [e']
  refine ⟨?_,?_,?_⟩
  · let b := fun z : (Fin d → ℂ) × (Fin d → ℂ) => a z.1 * a z.2
    have tb : Tendsto b (𝓝 (0,0)) (𝓝 1) := by
      have h₁ : Tendsto (fun z : (Fin d → ℂ) × (Fin d → ℂ) => a z.1) (𝓝 (0,0)) (𝓝 1) :=
        t.comp continuousAt_fst
      have h₂ : Tendsto (fun z : (Fin d → ℂ) × (Fin d → ℂ) => a z.2) (𝓝 (0,0)) (𝓝 1) :=
        t.comp continuousAt_snd
      simpa only [one_mul] using h₁.mul h₂
    apply holRead x ef hr b tb
    filter_upwards [continuousAt_fst.tendsto.eventually hI,
      continuousAt_snd.tendsto.eventually hI] with z hz hz' y
    have a₁ : MDifferentiableAt 𝓘(ℂ,(Fin d → ℂ) × (Fin d → ℂ))
        𝓘(ℂ,Fin d → ℂ) Prod.fst z := differentiableAt_fst.mdifferentiableAt
    have a₂ : MDifferentiableAt 𝓘(ℂ,(Fin d → ℂ) × (Fin d → ℂ))
        𝓘(ℂ,Fin d → ℂ) Prod.snd z := differentiableAt_snd.mdifferentiableAt
    exact (hz _).comp z (a₁.prodMk ((hz' y).comp z (a₂.prodMk mdifferentiableAt_const)))
  · simp only [a,inv_inv]
    apply holRead x ef hr F h
    filter_upwards [hF] with z hz y
    exact (hz y).comp z (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  · intro g
    let b := fun p => g * a p * g⁻¹
    have tb : Tendsto b (𝓝 0) (𝓝 1) := by
      simpa only [mul_one,mul_inv_cancel] using
        ((tendsto_const_nhds (x := g)).mul t).mul (tendsto_const_nhds (x := g⁻¹))
    apply holRead x ef hr b tb
    filter_upwards [hI] with z hz y
    exact (g.val.hol _).comp z ((hz (g.val.e.symm y)).comp z
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const))

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
/-- In every translated identity chart, the action is the fixed left
factor composed with the holomorphic inverse family of motions. -/
theorem evaluation [ChartedSpace (Fin d → ℂ) (polarizedGroup L)]
    [LieGroup 𝓘(ℂ,Fin d → ℂ) ⊤ (polarizedGroup L)]
    (hI : RegularMotion (fun p => (F p)⁻¹))
    (hs : ∀ (g : H) (p : Fin d → ℂ),
      (chartAt (Fin d → ℂ) g).symm p = g * (F p)⁻¹)
    (h0 : ∀ g : H, chartAt (Fin d → ℂ) g g = 0) :
    MDifferentiable ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun p : H × Y => p.1.val.e p.2) := by
  rintro ⟨g,y⟩
  let c := chartAt (Fin d → ℂ) g
  have hc : g ∈ c.source := mem_chart_source _ _
  have dc := (mdifferentiable_chart (I := 𝓘(ℂ,Fin d → ℂ)) g).mdifferentiableAt hc
  have hj : MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z))
      ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) (fun p : H × Y => (c p.1,p.2)) (g,y) :=
    (dc.comp (g,y) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have h := hI.self_of_nhds y
  have h' : MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun q => (F q.1).val.e.symm q.2) (c g,y) := by
    rw [show c g = 0 from h0 g]
    exact h
  apply ((g.val.hol _).comp (g,y) (h'.comp (f := fun p : H × Y => (c p.1,p.2)) (g,y) hj)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (c.open_source.eventually_mem hc)] with p hp
  have e : g * (F (c p.1))⁻¹ = p.1 := (hs g _).symm.trans (c.left_inv hp)
  exact (congrArg (fun k : H => k.val.e p.2) e).symm

end LieCoordinates
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
