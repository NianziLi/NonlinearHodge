import ComplexFiberBundle.Geometry.KahlerFibrations.LiftVariation
import ComplexFiberBundle.Geometry.KahlerFibrations.ScalarParameterDerivatives
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothPolarizedProducts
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
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open Multiplier

namespace Variation

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {U : Set B}
  {H : TotalLineAtlas X κ} {L : LineAtlas n Y ι}
  {j : B → Y → X.carrier} {s u : B}

local notation "Z" => Coord n

def dTau (H : TotalLineAtlas X κ) (j : B → Y → X.carrier) (s u : B)
    (k l : κ) (y : Y) : ℂ :=
  fderiv ℝ (fun t => H.τ k l (j t y)) s u / H.τ k l (j s y)

theorem patchHol {f : Y → ℂ} {y : Y}
    (h : ∀ (c : Patch n Y) (z : Z), z ∈ c.dom → c.param z = y →
      DifferentiableAt ℂ (f ∘ c.param) z) :
    MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f y := by
  obtain ⟨c,hc⟩ := patchCover (n := n) y
  obtain ⟨hx,he,hd⟩ := readSpec c hc
  apply ((h c _ hx he).mdifferentiableAt.comp y hd).congr_of_eventuallyEq
  filter_upwards [c.openImage.eventually_mem hc] with z hz
  exact congrArg f (readSpec c hz).2.1.symm

variable (hU : IsOpen U)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,(Coord n))) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (t,y))
    (hh : ∀ t ∈ U, MDifferentiable 𝓘(ℂ,(Coord n)) 𝓘(ℂ,X.model) (j t))
    (hs : s ∈ U)

include hU hj hh hs in
theorem dTau_hol (u : B) {k l : κ} {y : Y}
    (hk : j s y ∈ H.U k) (hl : j s y ∈ H.U l) :
    MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (dTau H j s u k l) y := by
  have den := ((H.hol k l _ hk hl).mdifferentiableAt (by simp)).comp y (hh s hs y)
  apply MDifferentiableAt.div (p := fun y => fderiv ℝ (fun t => H.τ k l (j t y)) s u)
    (q := H.τ k l ∘ j s) _ den (H.nonzero k l _ hk hl)
  apply patchHol
  intro c x hx he
  subst y
  let K := fun z : B × Z => H.τ k l (j z.1 (c.param z.2))
  apply scalar_parameter_derivative (K := K) (s := s) (z := x) _ u
  have dh : ContinuousAt (fun z : B × Z => (z.1,c.param z.2)) (s,x) :=
    continuousAt_fst.prodMk ((c.hol _ hx).continuousAt.comp continuousAt_snd)
  have dq := (hj s hs (c.param x)).continuousAt.comp (x := (s,x)) (f := fun z : B × Z => (z.1,c.param z.2)) dh
  filter_upwards [continuousAt_fst.tendsto.eventually (hU.eventually_mem hs),
    continuousAt_snd.tendsto.eventually (c.openDom.eventually_mem hx),
    dq.tendsto.eventually ((H.isOpen k).eventually_mem hk),
    dq.tendsto.eventually ((H.isOpen l).eventually_mem hl)] with p hp hq ha hb
  have h := H.hol k l _ ha hb
  exact ⟨joint_smooth (f := fun t => H.τ k l ∘ j t) hq
    ((ProductCorrection.realSmooth h).comp (f := Function.uncurry j) (p.1,c.param p.2) (hj p.1 hp _)),
    mdifferentiableAt_iff_differentiableAt.mp
      ((h.mdifferentiableAt (by simp)).comp (f := j p.1 ∘ c.param) p.2 ((hh p.1 hp _).comp _ (c.hol _ hq)))⟩

include hj hs in
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem tau_diff {k l : κ} {y : Y} (hk : j s y ∈ H.U k) (hl : j s y ∈ H.U l) :
    DifferentiableAt ℝ (fun t => H.τ k l (j t y)) s := by
  apply mdifferentiableAt_iff_differentiableAt.mp
  exact (((ProductCorrection.realSmooth (H.hol k l _ hk hl)).comp (f := Function.uncurry j) (s,y) (hj s hs y)).comp s
    (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

include hj hs in
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem dTau_add (u : B) {k l r : κ} {y : Y}
    (hk : j s y ∈ H.U k) (hl : j s y ∈ H.U l) (hr : j s y ∈ H.U r) :
    dTau H j s u k l y + dTau H j s u l r y = dTau H j s u k r y := by
  let a := fun t => H.τ k l (j t y)
  let b := fun t => H.τ l r (j t y)
  have ha : a s ≠ 0 := H.nonzero _ _ _ hk hl
  have hb : b s ≠ 0 := H.nonzero _ _ _ hl hr
  have hq : ContinuousAt (fun t => j t y) s :=
    (hj s hs y).continuousAt.comp (x := s) (f := fun t => (t,y)) (continuousAt_id.prodMk continuousAt_const)
  have he : (fun t => H.τ k r (j t y)) =ᶠ[𝓝 s] fun t => b t * a t := by
    filter_upwards [hq.eventually ((H.isOpen k).eventually_mem hk),
      hq.eventually ((H.isOpen l).eventually_mem hl),
      hq.eventually ((H.isOpen r).eventually_mem hr)] with t ht ht' ht''
    exact (H.cocycle k l r _ ht ht' ht'').symm
  have da : DifferentiableAt ℝ a s := tau_diff hj hs hk hl
  have db : DifferentiableAt ℝ b s := tau_diff hj hs hl hr
  have df := (db.hasFDerivAt.mul da.hasFDerivAt).fderiv
  unfold dTau
  rw [he.fderiv_eq,← H.cocycle k l r _ hk hl hr]
  change _ = fderiv ℝ (b * a) s u / (b s * a s)
  rw [df]
  change fderiv ℝ a s u / a s + fderiv ℝ b s u / b s =
    (b s * fderiv ℝ a s u + a s * fderiv ℝ b s u) / (b s * a s)
  field_simp

include hU hj hh hs in
theorem extend {I : Type*} {V : I → Set Y} (hv : ∀ i, IsOpen (V i))
    (cov : ∀ y, ∃ i, y ∈ V i) {k : I → κ} (sub : ∀ i, ∀ y ∈ V i, j s y ∈ H.U (k i))
    (b : I → Y → ℂ) (hb : ∀ i, ∀ y ∈ V i, MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (b i) y)
    (eq : ∀ i l, ∀ y ∈ V i ∩ V l, b i y - b l y = dTau H j s u (k l) (k i) y) :
    HasLiftVariation H L j s u := by
  choose r hr using cov
  let a := fun l y => b (r y) y + dTau H j s u (k (r y)) l y
  have e (i l y) (hy : y ∈ V i) (hl : j s y ∈ H.U l) :
      a l y = b i y + dTau H j s u (k i) l y := by
    have hh' := dTau_add hj hs u (sub _ _ (hr y)) (sub _ _ hy) hl
    rw [← eq i (r y) y ⟨hy,hr y⟩] at hh'
    unfold a
    rw [← hh']
    abel
  refine ⟨fun _ => a,?_,?_⟩
  · intro i l y _ hl
    have h := (hb (r y) y (hr y)).add (dTau_hol hU hj hh hs u (sub _ _ (hr y)) hl)
    apply h.congr_of_eventuallyEq
    filter_upwards [(hv _).eventually_mem (hr y),
      (hh s hs y).continuousAt.eventually ((H.isOpen _).eventually_mem hl)] with z hz hz'
    exact e (r y) l z hz hz'
  · intro i l i' l' y _ hl _ hl'
    rw [ProductCorrection.vectorD]
    change a l' y - a l y = dTau H j s u l l' y
    unfold a
    rw [← dTau_add hj hs u (sub _ _ (hr y)) hl hl']
    abel

end Variation
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
