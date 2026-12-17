import ComplexFiberBundle.Geometry.Mabuchi.RoofLowerDifference
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

private lemma slice_hessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → ℝ) (t : ℝ) (y : E) (hs : ContDiffAt ℝ ∞ F (t,y)) (w : E) :
    fderiv ℝ (fderiv ℝ (fun z => F (t,z))) y w w =
      fderiv ℝ (fderiv ℝ F) (t,y) (0,w) (0,w) := by
  let j : E → ℝ × E := fun z => (t,z)
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hd : fderiv ℝ j = fun _ => L := by
    funext x
    exact ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)).fderiv
  change fderiv ℝ (fderiv ℝ (F ∘ j)) y w w = _
  rw [secondChain F j y hs (by unfold j; fun_prop),hd,fderiv_fun_const]
  change fderiv ℝ F (t,y) 0 + _ = _
  rw [map_zero,zero_add]
  rfl

private theorem slice_candidate (hu : Endpoint Ω u) {a : ℝ → Y → ℝ}
    (ha : Subgeodesic Ω u v a) (c : Patch n Y) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {z : Coord n} {r : ℝ} (hd : ball z (4*r) ⊆ c.dom) :
    LocalRoof.Candidate ((2:ℝ) • Ω c) (envelope Ω u v t ∘ c.param) z r
      (a t ∘ c.param) := by
  have hs (y : Coord n) (hy : y ∈ ball z (4*r)) : ContDiffAt ℝ ∞ (localPath c a) (t,y) :=
    (ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨ht,hd hy⟩)
  refine ⟨?_,?_,fun y _ => ha.le_envelope (Ioo_subset_Icc_self ht) _⟩
  · intro y hy
    exact ((hs y hy).comp y (show ContDiffAt ℝ ∞ (fun x => (t,x)) y by fun_prop)).contDiffWithinAt
  · intro y hy w hw
    change 0 < 2 * (2 * Ω c y w (Complex.I • w)) +
      fderiv ℝ (fderiv ℝ (fun x => localPath c a (t,x))) y w w +
      fderiv ℝ (fderiv ℝ (fun x => localPath c a (t,x))) y (Complex.I • w) (Complex.I • w)
    rw [slice_hessian _ _ _ (hs y hy),slice_hessian _ _ _ (hs y hy)]
    have h₁ := ha.mixed c (t,y) ⟨ht,hd hy⟩ 0 0 w
    have h₂ := ((hu.base.1 c).2.2 y (hd hy)).2.2.1 w hw
    dsimp only at h₁
    linarith only [h₁,h₂]

variable [CompactSpace Y]

/-- At fixed interior time the envelope is the local roof with itself as obstacle.
Doubling the background form makes all smooth competitors strict. -/
theorem slice_lower (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {z h : Coord n} {r : ℝ} (hr : 0 < r)
    (hd : ball z (4*r) ⊆ c.dom) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : ∀ y ∈ ball z (4*r), ‖((2:ℝ) • Ω c) y‖ ≤ K)
    (hupper : ∀ y ∈ ball z (3*r), ∀ v' : Coord n, ‖v'‖ < r/4 →
      envelope Ω u v t (c.param (y+v')) + envelope Ω u v t (c.param (y-v')) -
      2*envelope Ω u v t (c.param y) ≤ C*‖v'‖^2)
    (hh : ‖h‖ < r/16) :
    -(2*(10*C+10*K+1)*‖h‖^2) ≤
      envelope Ω u v t (c.param (z+h)) + envelope Ω u v t (c.param (z-h)) -
      2*envelope Ω u v t (c.param z) := by
  let A := (2:ℝ) • Ω c
  let H := envelope Ω u v t ∘ c.param
  obtain ⟨_,a,ha,_⟩ := values_nonempty hu hv t (c.param z)
  have hf : LocalRoof.Candidate A H z r (a t ∘ c.param) := slice_candidate hu ha c ht hd
  have he (y : Coord n) (hy : y ∈ ball z (4*r)) :
      LocalRoof.envelope A H z r y = envelope Ω u v t (c.param y) := by
    refine le_antisymm (LocalRoof.envelope_le hf hy) (csSup_le
      (values_nonempty hu hv t (c.param y)) ?_)
    rintro _ ⟨b,hb,rfl⟩
    exact (slice_candidate hu hb c ht hd).le_envelope hy
  have hi : ball z (3*r) ⊆ ball z (4*r) := ball_subset_ball (by linarith)
  have hlow : ∀ y ∈ ball z (3*r), ∀ d : Coord n, ‖d‖ < r/4 →
      LocalRoof.envelope A H z r (y+d) + LocalRoof.envelope A H z r (y-d) -
      2 * LocalRoof.envelope A H z r y ≤ C * ‖d‖ ^ 2 := by
    intro y hy d hd'
    have hy' : ‖y-z‖ < 3*r := by rwa [← dist_eq_norm]
    have hp : y+d ∈ ball z (4*r) := by
      rw [mem_ball,dist_eq_norm,add_sub_right_comm]
      linarith only [norm_add_le (y-z) d,hy',hd',hr]
    have hm : y-d ∈ ball z (4*r) := by
      rw [mem_ball,dist_eq_norm,sub_right_comm]
      linarith only [norm_sub_le (y-z) d,hy',hd',hr]
    rw [he _ hp,he _ hm,he _ (hi hy)]
    exact hupper y hy d hd'
  have hz : z ∈ ball z (3*r) := mem_ball_self (by positivity)
  have hp : z+h ∈ ball z (3*r) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    linarith
  have hm : z-h ∈ ball z (3*r) := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith
  rw [← he _ (hi hp),← he _ (hi hm),← he _ (hi hz)]
  exact LocalRoof.PlaneTest.lower_pair hr hf (fun y hy => hA y
    (closedBall_subset_ball (by linarith : 7*r/2 < 4*r) hy)) hK hC hlow hz hh hp hm

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
