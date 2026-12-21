import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothPolarizedPotentials
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedLocalClass
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas

/-!
# Polarization on a twisted elliptic ruling

The line atlas is the product of a degree-one theta line from the
elliptic base and the dual tautological line in each projective fibre.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted
open private anchored_difference from NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothPolarizedPotentials
open FlatFS (Z linePotential linePotential_apply)

set_option maxHeartbeats 850000

variable (u : ℂ)

def localFrame (p : Bool × ℂ) : OpenPartialHomeomorph (Twisted u) Z :=
  chart u p.1 p.2

def lineFactor (p q : Bool × ℂ) (y : Twisted u) : ℂ :=
  let x := localFrame u p y
  let c := localFrame u q y 0 - x 0
  Factors.factor p.1 q.1 (ρ u c) c (x 0) (x 1)

theorem frame_overlap {p q : Bool × ℂ} {y : Twisted u}
    (hp : y ∈ (localFrame u p).source) (hq : y ∈ (localFrame u q).source) :
    ∃ c ∈ Examples.Square.lattice, ∀ᶠ t in 𝓝 y,
      let x := localFrame u p t
      localFrame u q t 0 = x 0 + c ∧
      localFrame u q t 1 = Factors.read p.1 q.1 (ρ u c) (x 1) ∧
      (p.1 ≠ q.1 → x 1 ≠ 0) ∧
      lineFactor u p q t = Factors.factor p.1 q.1 (ρ u c) c (x 0) (x 1) := by
  obtain ⟨c,hc,h⟩ := Twisted.change u p.1 q.1 p.2 q.2 y hp hq
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with t ht
  have he : localFrame u q t 0 = localFrame u p t 0 + c :=
    congrFun ht.1 0
  refine ⟨he,congrFun ht.1 1,ht.2,?_⟩
  simp only [lineFactor,he,add_sub_cancel_left]

theorem lineFactor_ne (p q : Bool × ℂ) (y : Twisted u)
    (hp : y ∈ (localFrame u p).source) (hq : y ∈ (localFrame u q).source) :
    lineFactor u p q y ≠ 0 := by
  obtain ⟨c,_,h⟩ := frame_overlap u hp hq
  obtain ⟨_,_,hn,he⟩ := h.self_of_nhds
  rw [he]
  exact Factors.factor_ne _ _ (ρ_ne u c) hn

theorem lineFactor_add (p q r : Bool × ℂ) (y : Twisted u)
    (hp : y ∈ (localFrame u p).source) (hq : y ∈ (localFrame u q).source)
    (hr : y ∈ (localFrame u r).source) :
    lineFactor u q r y * lineFactor u p q y = lineFactor u p r y := by
  obtain ⟨c,hc,h⟩ := frame_overlap u hp hq
  obtain ⟨d,hd,k⟩ := frame_overlap u hq hr
  obtain ⟨ha,hb,hn,he⟩ := h.self_of_nhds
  obtain ⟨ha',_,_,he'⟩ := k.self_of_nhds
  have ht : localFrame u r y 0 - localFrame u p y 0 = c + d := by
    rw [ha',ha,add_assoc,add_sub_cancel_left]
  rw [he',he,ha,hb,Factors.factor_add p.1 q.1 r.1 (ρ_ne u _) (ρ_ne u _) hc hd hn]
  simp only [lineFactor,ht,ρ_add]

theorem localFrame_hol (p : Bool × ℂ) (d : Patch 2 (Twisted u)) {x : Z} (hx : x ∈ d.dom)
    (hp : d.param x ∈ (localFrame u p).source) :
    ContDiffAt ℂ ∞ (localFrame u p ∘ d.param) x :=
  FlatFS.param_hol (patch u p.1 p.2) rfl rfl d hx hp

theorem lineFactor_hol (p q : Bool × ℂ) (d : Patch 2 (Twisted u)) (x : Z)
    (hx : x ∈ d.dom) (hp : d.param x ∈ (localFrame u p).source)
    (hq : d.param x ∈ (localFrame u q).source) :
    ContDiffAt ℂ ∞ (lineFactor u p q ∘ d.param) x := by
  obtain ⟨c,_,h⟩ := frame_overlap u hp hq
  let f := localFrame u p ∘ d.param
  have hf (j : Fin 2) : ContDiffAt ℂ ∞ (fun z => f z j) x :=
    (ContinuousLinearMap.proj j : Z →L[ℂ] ℂ).contDiff.contDiffAt.comp x
      (localFrame_hol u p d hx hp)
  have h₁ := (Factors.theta_hol c).contDiffAt.comp x (hf 0)
  have h₂ := (Factors.line_hol p.1 q.1 (ρ u c)).contDiffAt.comp x (hf 1)
  have hn := Factors.line_ne p.1 q.1 (ρ_ne u c) h.self_of_nhds.2.2.1
  apply (h₁.div h₂ hn).congr_of_eventuallyEq
  exact ((d.hol x hx).continuousAt.eventually h).mono fun _ h => h.2.2.2

def polarization : LineAtlas 2 (Twisted u) (Bool × ℂ) where
  U p := (localFrame u p).source
  isOpen p := (localFrame u p).open_source
  cover := chart_cover u
  τ := lineFactor u
  nonzero := lineFactor_ne u
  cocycle := lineFactor_add u
  hol := lineFactor_hol u

theorem weight_change (p q : Bool × ℂ) (y : Twisted u)
    (hp : y ∈ (polarization u).U p) (hq : y ∈ (polarization u).U q) :
    linePotential (localFrame u q y) = linePotential (localFrame u p y) +
      height ((polarization u).τ p q y) := by
  obtain ⟨c,hc,h⟩ := frame_overlap u (p := p) (q := q) hp hq
  obtain ⟨ha,hb,hn,he⟩ := h.self_of_nhds
  rw [linePotential_apply,linePotential_apply,ha,hb,
    show (polarization u).τ p q y = _ from he]
  exact Factors.factor_weight p.1 q.1 (ρ_norm u c) _ _ _ hn

theorem inChernClass {om : Forms 2 (Twisted u)} (ho : Kahler om)
    (hl : ∀ i z x, x ∈ (patch u i z).dom →
      om (patch u i z) x = FlatFS.metric 1 (Real.pi)⁻¹ x) :
    InChernClass (polarization u) om :=
  FlatFS.line_class (polarization u) (localFrame u) (fun p => patch u p.1 p.2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (weight_change u) ho (fun p => hl p.1 p.2)

/-- Every Kähler metric representing this Chern class differs from the
split reference metric by the Hessian of one global smooth function. -/
theorem potential_difference {om η : Forms 2 (Twisted u)} (ho : Kahler om)
    (hl : ∀ i z x, x ∈ (patch u i z).dom →
      om (patch u i z) x = FlatFS.metric 1 (Real.pi)⁻¹ x)
    (hη : Kahler η) (hη' : InChernClass (polarization u) η) :
    ∃ p : C(Twisted u,ℝ), SmoothPotential (n := 2) p ∧
      ∀ (d : Patch 2 (Twisted u)) x, x ∈ d.dom → ∀ v w,
        η d x v w = om d x v w + 2 * ddc p d x v w := by
  obtain ⟨p,hp,_,he⟩ := anchored_difference ho (inChernClass u ho hl) hη hη'
  exact ⟨p,hp,he⟩

end NonlinearBKNMorphism.Polarized.Jumping.Twisted
