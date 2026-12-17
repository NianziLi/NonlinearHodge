import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothPolarizedPotentials
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKAntiTransition
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCartan
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCompactPositivity

noncomputable section
open Set Filter
open scoped Classical Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

/-- Reconstruct the form from the potential, taking zero outside each
chart domain as in the definition of LocalKahler. -/
def reconstructed (Ω : Forms n Y) (u : Y → ℝ) : Forms n Y :=
  fun c x => if x ∈ c.dom then Ω c x + (2:ℝ) • curv (u ∘ c.param) x else 0

theorem reconstructed_apply (Ω : Forms n Y) (u : Y → ℝ)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) (v w : Coord n) :
    reconstructed Ω u c x v w = Ω c x v w + 2 * ddc u c x v w := by
  simp only [reconstructed,ite_eq_left hx,add_apply,smul_apply,smul_eq_mul,curv_apply]
  rfl

private theorem second_comp {g : Coord n → Coord n} {f : Coord n → ℝ} {x : Coord n}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f (g x)) (a b : Coord n) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x a b =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x a b) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x a) (fderiv ℝ g x b) := by
  have dg := hg.differentiableAt (by simp)
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) (g x) := hf.fderiv_right (by simp)
  have h := (((hf'.differentiableAt (by simp)).hasFDerivAt.comp x dg.hasFDerivAt).clm_comp
    (hg'.differentiableAt (by simp)).hasFDerivAt)
  have hg1 : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  have hf1 : ContDiffAt ℝ 1 f (g x) := hf.of_le (by simp)
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [hg1.eventually (by simp),dg.continuousAt.eventually
      (hf1.eventually (by simp))] with z hz hgz
    exact fderiv_comp z (hgz.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  exact congrArg (fun L : Bilinear n => L a b) (h.congr_of_eventuallyEq he).fderiv

/-- The second derivative of a holomorphic chart change disappears
from the alternating complex Hessian. -/
private theorem ddc_change (hu : SmoothPotential (n := n) u)
    (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) (v w : Coord n) :
    ddc u c x v w = ddc u d (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hn := antiTransition_hol c d x g hx hy hg he
  have h := contDiffAt_of_eventually_differentiableAt hn
  have hs := h.isSymmSndFDerivAt (by simp)
  have hc := second_comp h ((hu.2 d).contDiffAt (d.openDom.mem_nhds hy))
  have hf : u ∘ c.param =ᶠ[𝓝 x] (u ∘ d.param) ∘ g := he.mono fun _ hz => congrArg u hz
  have ht (a b : Coord n) : fderiv ℝ (fderiv ℝ g) x b (Complex.I • a) =
      Complex.I • fderiv ℝ (fderiv ℝ g) x a b := by
    rw [hs.eq b,antiTransition_hess hn]
  simp only [ddc,hf.fderiv.fderiv_eq,hc,antiTransition_linear hg,ht]
  rw [hs.eq w v]
  ring

theorem reconstructed_change (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) (v w : Coord n) :
    reconstructed Ω u c x v w =
      reconstructed Ω u d (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  rw [reconstructed_apply Ω u c hx,reconstructed_apply Ω u d hy,
    hΩ.2 c d x g hx hy hg he,ddc_change hu c d x g hx hy hg he]

section Joint
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set X}

private theorem smoothSpatialDerivative {U : Set (Coord n)}
    {f : X → Coord n → F} (hd : IsOpen D) (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun q : X × Coord n => f q.1 q.2) (D ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun q : X × Coord n => fderiv ℝ (f q.1) q.2) (D ×ˢ U) := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen (hd.prod ho)).mp hf
  apply (h.2.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ X (Coord n)))).congr
  intro q hq
  have hq' : DifferentiableAt ℝ (fun t : X × Coord n => f t.1 t.2) (q.1,q.2) :=
    h.1.differentiableAt ((hd.prod ho).mem_nhds hq)
  have hd' := hq'.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  exact hd'.fderiv

theorem reconstructed_smooth (hd : IsOpen D) (hΩ : Kahler Ω) {p : X → Y → ℝ}
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : X × Coord n => p q.1 (c.param q.2)) (D ×ˢ c.dom)) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : X × Coord n => reconstructed Ω (p q.1) c q.2) (D ×ˢ c.dom) := by
  let f := fun x => p x ∘ c.param
  have hh := smoothSpatialDerivative (f := fun x => fderiv ℝ (f x)) hd c.openDom
    (smoothSpatialDerivative (f := f) hd c.openDom (hp c))
  let flip : Bilinear n →L[ℝ] Bilinear n :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Coord n) (Coord n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ flip :=
    ContinuousLinearMap.contDiff (E := Bilinear n) (F := Bilinear n) _
  have hg := (hf.comp_contDiffOn hh).clm_comp (contDiffOn_const (c := J n))
  have hs : ContDiffOn ℝ ∞ (fun q : X × Coord n => curv (f q.1) q.2) (D ×ˢ c.dom) :=
    (hg.sub (hf.comp_contDiffOn hg)).const_smul ((2:ℝ)⁻¹)
  have ha : ContDiffOn ℝ ∞ (fun q : X × Coord n => Ω c q.2) (D ×ˢ c.dom) :=
    (hΩ.1 c).1.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  apply (ha.add (hs.const_smul (2:ℝ))).congr
  intro q hq
  exact ite_eq_left hq.2

end Joint

/-- The complex Hessian has type (1,1) and is closed, so positivity
is the only condition left for the reconstructed form to be Kähler. -/
theorem reconstructed_kahler (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hp : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v : Coord n, v ≠ 0 →
      0 < reconstructed Ω u c x v (Complex.I • v)) :
    Kahler (reconstructed Ω u) := by
  refine ⟨fun c => ?_,reconstructed_change hΩ hu⟩
  have hloc := hΩ.1 c
  have hs (x : Coord n) (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (u ∘ c.param) x :=
    (hu.2 c).contDiffAt (c.openDom.mem_nhds hx)
  have he (x : Coord n) (hx : x ∈ c.dom) :
      reconstructed Ω u c =ᶠ[𝓝 x] Ω c + (2:ℝ) • curv (u ∘ c.param) := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    simp only [reconstructed,ite_eq_left hz, Pi.add_apply, Pi.smul_apply]
  refine ⟨?_,fun x hx => by simp [reconstructed,hx],?_⟩
  · intro x hx
    have h := (hloc.1.contDiffAt (c.openDom.mem_nhds hx)).add
      ((curv_smooth (hs x hx)).const_smul (2:ℝ))
    exact (h.congr_of_eventuallyEq (he x hx)).contDiffWithinAt
  intro x hx
  obtain ⟨halt,hj,_,hcl⟩ := hloc.2.2 x hx
  refine ⟨?_,?_,hp c x hx,?_⟩
  · intro v
    rw [reconstructed_apply Ω u c hx,halt]
    simp [ddc]
  · intro v w
    have h := (hs x hx).isSymmSndFDerivAt (by simp)
    rw [reconstructed_apply Ω u c hx,reconstructed_apply Ω u c hx,hj]
    simp only [ddc,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
    rw [h.eq (Complex.I • w) v,h.eq (Complex.I • v) w]
    ring
  · intro a b e
    have h0 := (hloc.1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    have h1 := (curv_smooth (hs x hx)).differentiableAt (by simp)
    have hd := (h0.hasFDerivAt.add (h1.hasFDerivAt.const_smul (2:ℝ))).congr_of_eventuallyEq
      (he x hx)
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    linarith only [hcl a b e,curv_closed (hs x hx) a b e]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth Kähler extension on an open neighborhood of the parameter
set S. Neither positivity nor the Chern class is assumed outside S. -/
theorem extend_polarized_forms {D S : Set (E × ℝ)} (hd : IsOpen D) (hi : S ⊆ D)
    {H : LineAtlas n Y ι} {η : E → ℝ → Forms n Y} {Ω : Forms n Y}
    (hΩ : Kahler Ω) (hΩ' : InChernClass H Ω)
    (ho : ∀ b t, (b,t) ∈ S → Kahler (η b t))
    (hclass : ∀ b t, (b,t) ∈ S → InChernClass H (η b t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)) :
    ∃ (D' : Set (E × ℝ)) (ρ : E → ℝ → Forms n Y),
      IsOpen D' ∧ S ⊆ D' ∧ (∀ b t, (b,t) ∈ S → ρ b t = η b t) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => ρ q.1.1 q.1.2 c q.2) (D' ×ˢ c.dom)) ∧
      (∀ b t, (b,t) ∈ D' → Kahler (ρ b t)) := by
  obtain ⟨p,hp,hps,he⟩ := extend_polarized_potentials hd hi hΩ hΩ' ho hclass hs
  let ρ := fun b t => reconstructed Ω (p b t)
  have hr (b t) (hbt : (b,t) ∈ S) : ρ b t = η b t := by
    funext c x
    by_cases hx : x ∈ c.dom
    · apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      exact (reconstructed_apply Ω (p b t) c hx v w).trans (he b t hbt c x hx v w).symm
    · rw [((ho b t hbt).1 c).2.1 x hx]
      simp [ρ,reconstructed,hx]
  have hK (b t) (hbt : (b,t) ∈ S) : Kahler (ρ b t) := by
    rw [hr b t hbt]
    exact ho b t hbt
  have hc := reconstructed_smooth (p := fun q : E × ℝ => p q.1 q.2) hd hΩ hps
  obtain ⟨D',hd',hi',hsub,hpos⟩ := shrink_positive hd hi (ρ := ρ) hc
    (fun b t hbt => reconstructed_change hΩ (hp b t hbt)) hK
  exact ⟨D',ρ,hd',hi',hr,fun c => (hc c).mono (Set.prod_mono hsub (Set.Subset.refl _)),
    fun b t hbt => reconstructed_kahler hΩ (hp b t (hsub hbt)) (hpos b t hbt)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
