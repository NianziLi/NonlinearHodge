import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedLocalFamily
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PatchPullback

/-!
# No continuous relative cscK metric in the elementary modification charts

Only the two vertical pullback coefficients at the marked points need
to be continuous in the total variables. This condition makes sense for
a family of forms on the individual fibers, without a form on the total
space or any horizontal component.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 220000

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

section Coefficients

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Pull back a fiber form along a local parametrization, using a
holomorphic patch at the image point. -/
def coefficient (om : Forms n Y) (p : Coord n → Y) (x : Coord n) : Bilinear n :=
  let d : Patch n Y := Classical.choose (patchCover (p x))
  PatchPullback.pull (om d) (reader d ∘ p) x

theorem coefficient_patch {om : Forms n Y} (h : Kahler om) (c : Patch n Y)
    {p : Coord n → Y} {x : Coord n} (hx : x ∈ c.dom)
    (he : p =ᶠ[𝓝 x] c.param) : coefficient om p x = om c x := by
  let d : Patch n Y := Classical.choose (patchCover (p x))
  have hd : p x ∈ chartSet d := Classical.choose_spec (patchCover (p x))
  let g := reader d ∘ p
  have hp : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) p x :=
    (c.hol x hx).congr_of_eventuallyEq he
  have hg : DifferentiableAt ℂ g x :=
    mdifferentiableAt_iff_differentiableAt.mp ((readSpec d hd).2.2.comp x hp)
  have heq : ∀ᶠ y in 𝓝 x, c.param y = d.param (g y) := by
    filter_upwards [he,hp.continuousAt.eventually (d.openImage.eventually_mem hd)] with y e hy
    exact e.symm.trans (readSpec d hy).2.1.symm
  ext v w
  exact (h.2 c d x g hx (readSpec d hd).1 hg heq v w).symm

end Coefficients

def localP (s : ℂ) (x : Coord 2) : Twisted (complexTwist s) :=
  modifiedPoint s (x 0) (x 1) 1

def localQ (s : ℂ) (x : Coord 2) : Twisted (complexTwist s) :=
  modifiedPoint s (x 0) 1 (x 1)

def RelativeContinuous (om : ∀ s : ℂ, Forms 2 (Twisted (complexTwist s))) : Prop :=
  ContinuousAt (fun q : ℂ × Coord 2 => coefficient (om q.1) (localP q.1) q.2) (0,0) ∧
  ContinuousAt (fun q : ℂ × Coord 2 => coefficient (om q.1) (localQ q.1) q.2) (0,0)

theorem localP_real (t : ℝ) {x : Coord 2} (hx : x ∈ (family t).p.dom) :
    localP t x = (family t).p.param x := by
  rw [localP,modified_real]
  by_cases ht : t = 0
  · subst t
    have he : (family 0).p = patch (realTwist 0) false 0 := by simp [family]
    rw [he,patch_param]
    simp
    rfl
  rw [family_p ht] at hx ⊢
  rw [source _ _ _ _ hx]
  simp [ht]
  rfl

theorem localQ_real (t : ℝ) {x : Coord 2} (hx : x ∈ (family t).q.dom) :
    localQ t x = (family t).q.param x := by
  rw [localQ,modified_real]
  by_cases ht : t = 0
  · subst t
    have he : (family 0).q = patch (realTwist 0) true 0 := by simp [family]
    rw [he,patch_param]
    simp
    rfl
  rw [family_q ht] at hx ⊢
  rw [target _ _ _ _ hx]
  simp [ht]
  rfl

theorem p_read (t : ℝ) {om : Forms 2 (Twisted (complexTwist t))}
    (h : Kahler om) (x : Coord 2) (hx : x ∈ (family t).p.dom) :
    om (family t).p x = coefficient om (localP t) x := by
  symm
  apply coefficient_patch h _ hx
  filter_upwards [(family t).p.openDom.eventually_mem hx] with y hy using localP_real t hy

theorem q_read (t : ℝ) {om : Forms 2 (Twisted (complexTwist t))}
    (h : Kahler om) (x : Coord 2) (hx : x ∈ (family t).q.dom) :
    om (family t).q x = coefficient om (localQ t) x := by
  symm
  apply coefficient_patch h _ hx
  filter_upwards [(family t).q.openDom.eventually_mem hx] with y hy using localQ_real t hy

private theorem along_real {F : ℂ × Coord 2 → Bilinear 2} {G : Space → Bilinear 2}
    (hf : ContinuousAt F (0,0))
    (he : ∀ᶠ z in 𝓝 (0:Space), G z = F ((z.1:ℂ),z.2)) : ContinuousAt G (0,0) := by
  let r := fun z : Space => ((z.1 : ℂ),z.2)
  have hr : Continuous r := (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd
  have h₀ : r 0 = (0,0) := by simp [r]
  rw [← h₀] at hf
  exact (hf.comp (f := r) hr.continuousAt).congr_of_eventuallyEq he

private theorem transfer_axis {U : Set (Coord 2)} (hu : U ∈ 𝓝 0)
    (P : ℝ → Prop) (f : ℂ × Coord 2 → Bilinear 2) (g : Space → Bilinear 2)
    (hf : ContinuousAt f (0,0)) (hc : ∀ᶠ t in 𝓝 (0:ℝ), P t)
    (hp : ∀ t, P t → ∀ x ∈ U, g (t,x) = f ((t:ℂ),x)) :
    ContinuousAt g (0,0) := by
  have hdom : ∀ᶠ z in 𝓝 (0:Space), z.2 ∈ U :=
    (continuous_snd.tendsto (0:Space)).eventually hu
  have hclass : ∀ᶠ z in 𝓝 (0:Space), P z.1 :=
    (continuous_fst.tendsto (0:Space)).eventually hc
  apply along_real hf
  filter_upwards [hdom,hclass] with z hz ht
  exact hp z.1 ht z.2 hz

private theorem transfer_real (w : ∀ t, Forms 2 (family t).Y)
    (f g : ℂ × Coord 2 → Bilinear 2)
    (hf : ContinuousAt f (0,0)) (hg : ContinuousAt g (0,0))
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), (family t).Csc (w t))
    (hp : ∀ t, Kahler (w t) → ∀ x ∈ (family t).p.dom, w t (family t).p x = f ((t:ℂ),x))
    (hq : ∀ t, Kahler (w t) → ∀ x ∈ (family t).q.dom, w t (family t).q x = g ((t:ℂ),x)) :
    False := by
  have hu := (family 0).q.openDom.mem_nhds central_q
  refine obstruction w hc
    (transfer_axis hu (fun t => (family t).Csc (w t)) f (fun z => w z.1 (family z.1).p z.2) hf hc ?_)
    (transfer_axis hu (fun t => (family t).Csc (w t)) g (fun z => w z.1 (family z.1).q z.2) hg hc ?_)
  · exact fun t ht x hx => hp t ht.1 x (by rwa [(uniform_domains t).1])
  · exact fun t ht x hx => hq t ht.1 x (by rwa [(uniform_domains t).2])

theorem relative_obstruction (om : ∀ s : ℂ, Forms 2 (Twisted (complexTwist s)))
    (hc : ∀ᶠ s in 𝓝 (0:ℂ), inClass (complexTwist s) (om s)) (h : RelativeContinuous om) : False := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  exact transfer_real (fun t => om t)
    (fun z => coefficient (om z.1) (localP z.1) z.2)
    (fun z => coefficient (om z.1) (localQ z.1) z.2)
    h.1 h.2 (ht.eventually hc)
    (fun t => p_read t (om := om t)) (fun t => q_read t (om := om t))

theorem relative_counterexample :
    (∀ s : ℂ, ∃ om : Forms 2 (Twisted (complexTwist s)), inClass (complexTwist s) om) ∧
    ¬∃ om : ∀ s : ℂ, Forms 2 (Twisted (complexTwist s)),
      (∀ᶠ s in 𝓝 (0:ℂ), inClass (complexTwist s) (om s)) ∧ RelativeContinuous om := by
  refine ⟨complex_fiberwise,?_⟩
  rintro ⟨om,hc,h⟩
  exact relative_obstruction om hc h

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

