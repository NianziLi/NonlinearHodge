import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMeasurement
import ComplexFiberBundle.Geometry.KahlerFibrations.LiftableSamples
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionTopology
import ComplexFiberBundle.Geometry.KahlerFibrations.ExtractPolarizedVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.LinearLiftOfVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.LocalCoordinates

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

local instance naturalTopology : TopologicalSpace (polarizedGroup L) :=
  actionTopology (evalGroup (polarizedGroup L))

local instance groupTopology : IsTopologicalGroup (polarizedGroup L) :=
  (actionTopology_spec.{_,0} L).1

variable (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    {F : (Fin d → ℂ) → polarizedGroup L}

local notation "H" => polarizedGroup L


/-- A sequence escaping the identity with every sampled displacement
zero would yield a nonzero liftable field annihilated by all the samples. -/
theorem isolated
    (sep : ∀ V : holFields Z Y, (∃ b, LinearLift L V b) →
      (∀ i, l i (V.val (x i)) = 0) → V = 0) :
    ∀ᶠ g in 𝓝 (1:H), (∀ i, l i (obs x g i - origin Z (x i)) = 0) → g = 1 := by
  let : SecondCountableTopology (polarizedGroup L) := (actionTopology_spec.{_,0} L).2.2.1
  by_contra h
  obtain ⟨g,hg,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  have hn (m) : (g m).val ≠ 1 := fun hz => he m (fun _ => Subtype.ext hz)
  have hd (m) : ∀ i, l i (obs x (g m) i - origin Z (x i)) = 0 := by
    by_contra hz
    exact he m (fun e => (hz e).elim)
  obtain ⟨φ,_,r,hr,ht,W,hw,hv,hq⟩ := extractPolarizedVelocity (fun m => (g m).val)
    (jointTendsto L g hg) hn x l hd
  exact hw (sep W (linearLift_of_velocity L (fun m => (g (φ m)).property) hv ht hr) hq)

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem observeInside :
    ∀ᶠ g in 𝓝 (1:H), ∀ i, g.val.e (x i) ∈ (chartAt Z (x i)).source := by
  apply eventually_all.mpr
  intro i
  have h : Continuous (fun g : polarizedGroup L => g.val.e (x i)) :=
    (actionTopology_spec.{_,0} L).2.2.2.1.comp (continuous_id.prodMk continuous_const)
  exact (h.tendsto 1).eventually ((chartAt Z (x i)).open_source.eventually_mem
    (mem_chart_source _ _))

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem observeContinuous :
    ∀ᶠ g in 𝓝 (1:H), ContinuousAt (obs x (L := L)) g := by
  filter_upwards [observeInside (L := L) x] with g hg
  apply continuousAt_pi.mpr
  intro i
  have h : Continuous (fun g : polarizedGroup L => g.val.e (x i)) :=
    (actionTopology_spec.{_,0} L).2.2.2.1.comp (continuous_id.prodMk continuous_const)
  exact ((chartAt Z (x i)).continuousAt (hg i)).comp
    (f := fun g : polarizedGroup L => g.val.e (x i)) h.continuousAt

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem regular_continuous (hF : RegularMotion F) :
    ∀ᶠ p in 𝓝 (0:Fin d → ℂ), ContinuousAt F p :=
  hF.mono fun p h => (actionTopology_spec.{_,0} L).2.2.2.2 _ F p fun y => (h y).continuousAt

/-- The chart and its inverse are induced by genuine group elements.
The chart is read from a holomorphic function of finitely many points. -/
theorem chart
    (h₀ : F 0 = 1) (hF : RegularMotion F)
    (hD : ∀ (v : Fin d → ℂ) (i),
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i)
    (sep : ∀ V : holFields Z Y, (∃ b, LinearLift L V b) →
      (∀ i, l i (V.val (x i)) = 0) → V = 0) :
    ∃ (e : OpenPartialHomeomorph (polarizedGroup L) (Fin d → ℂ))
      (r : (Fin d → Z) → (Fin d → ℂ)), 1 ∈ e.source ∧ e 1 = 0 ∧
      (∀ g, e g = r (obs x g)) ∧ (∀ p, e.symm p = (F p)⁻¹) ∧
      ∀ᶠ z in 𝓝 (obs x (1:H)), DifferentiableAt ℂ r z := by
  obtain ⟨r,hr,h,h'⟩ := parameters x l h₀ hF hD
  let f := r ∘ (obs x (L := L))
  let a := fun p => (F p)⁻¹
  have ha : a 0 = 1 := by simp only [a,h₀,inv_one]
  have co := observeContinuous (L := L) x
  have cf : ∀ᶠ g in 𝓝 (1:H), ContinuousAt f g := by
    filter_upwards [co,co.self_of_nhds.tendsto.eventually h] with g hg ht
    exact ht.1.continuousAt.comp hg
  have ca : ∀ᶠ p in 𝓝 (0:Fin d → ℂ), ContinuousAt a p :=
    (regular_continuous hF).mono fun p hp => hp.inv
  have tf : Tendsto f (𝓝 (1:H)) (𝓝 0) := hr ▸ cf.self_of_nhds.tendsto
  have ta : Tendsto a (𝓝 0) (𝓝 1) := ha ▸ ca.self_of_nhds.tendsto
  have tl : Tendsto (fun g : H => F (f g) * g) (𝓝 1) (𝓝 1) := by
    have e := ((regular_continuous hF).self_of_nhds.tendsto.comp tf).mul tendsto_id
    rw [h₀,one_mul] at e
    exact e
  have eq (g : H) (hg : ∀ i, g.val.e (x i) ∈ (chartAt Z (x i)).source)
      (p : Fin d → ℂ) (i) : readSamples x l F (obs x g,p) i =
      l i (obs x (F p * g) i - origin Z (x i)) := by
    unfold readSamples obs
    simp only [(chartAt Z (x i)).left_inv (hg i)]
    rfl
  have left : ∀ᶠ g in 𝓝 (1:H), a (f g) = g := by
    filter_upwards [observeInside (L := L) x,co.self_of_nhds.tendsto.eventually h,
      tl.eventually (isolated x l sep)] with g hg ht hz
    have he : F (f g) * g = 1 := hz (fun i => (eq g hg (f g) i).symm.trans (congrFun ht.2 i))
    exact (eq_inv_of_mul_eq_one_right he).symm
  have right : ∀ᶠ p in 𝓝 (0:Fin d → ℂ), f (a p) = p := by
    have te : Tendsto (fun p => (obs x (a p),p)) (𝓝 0) (𝓝 (obs x (1:H),0)) :=
      (co.self_of_nhds.tendsto.comp ta).prodMk_nhds tendsto_id
    filter_upwards [ta.eventually (observeInside (L := L) x),te.eventually h'] with p hp he
    apply he
    funext i
    rw [eq _ hp p]
    change l i (obs x (F p * (F p)⁻¹) i - _) = 0
    rw [mul_inv_cancel,observe_one,sub_self,map_zero]
  obtain ⟨e,he,ef,ea⟩ := localCoordinates (f := f) (g := a) hr ha cf ca left right
  exact ⟨e,r,he,(ef 1).trans hr,ef,ea,h.mono fun _ hz => hz.1⟩

end LieCoordinates
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
