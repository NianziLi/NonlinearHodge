import ComplexFiberBundle.Geometry.Mabuchi.SegmentTest
import ComplexFiberBundle.Geometry.Mabuchi.PerturbEndpoints
import ComplexFiberBundle.Geometry.Mabuchi.PerturbPairing
import ComplexFiberBundle.Geometry.Mabuchi.OrbitCriticalPoint

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
open WeakGeodesic OrbitMinimum HolomorphicVariation IntegralTransport

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
  [T2Space Y] {Ω A B η : Forms n Y} {r : ℝ} {u v : Y → ℝ}

open GeodesicTrace Equivariant VolumeComparison

/-- Integrated endpoint tests along pairs of nearby metrics suffice
to identify two constant-scalar-curvature metrics balanced against
the same smooth volume. -/
theorem balanced_unique
    (hΩ : Kahler Ω) (hη : Kahler η)
    (hu : RepresentsForm Ω A u) (hv : RepresentsForm Ω B v)
    (ha : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (A c) x = r)
    (hb : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (B c) x = r)
    (ua : Agrees A (kahlerVolume η)) (vb : Agrees B (kahlerVolume η))
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q r) :
    A = B := by
  let μ := kahlerVolume η
  let : IsFiniteMeasure μ := volume_finite hη
  let : μ.IsOpenPosMeasure := by
    dsimp [μ]
    rw [← dV_eq_kahlerVolume hη,← volumeOf_eq_dV hη]
    exact ⟨fun _ h₁ h₂ => (Orbit.volume_positive hη h₁ h₂).ne'⟩
  have hU : Endpoint Ω u := ⟨hΩ,hu.1,A,hu.2⟩
  have hV : Endpoint Ω v := ⟨hΩ,hv.1,B,hv.2⟩
  obtain ⟨M,hM,h⟩ := endpoint_bound hU hV
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  refine forms_of_contact hu.1 hv.1 hu.2.1 hv.2.1 hu.2.2 hv.2.2
    (F := envelope Ω u v) (fun _ h' y => envelope_le_chord hU hV (Ioo_subset_Icc_self h') y)
    (fun c _ hz _ hf ht' => envelope_test hU hV c ht hz hf ht') ?_
  apply Measure.dense_of_ae (μ := μ)
  apply midpoint_ae (a := u) (b := v) (m := envelope Ω u v (1/2))
  · exact ((compactIntegral hu.1.1).add (compactIntegral hv.1.1)).sub
      ((envelope_integrable hU hV (Ioo_subset_Icc_self ht) μ).const_mul 2)
  · intro y
    have h' := envelope_le_chord hU hV (Ioo_subset_Icc_self ht) y
    unfold WeakGeodesic.chord at h'
    linarith
  intro ε hε
  have hbound : 0 < M + 2 + 1 := by linarith
  obtain ⟨a,H⟩ := perturb_pairing hu.2.1 hη ha ua (half_pos hε) hbound
  obtain ⟨b,J⟩ := perturb_pairing hv.2.1 hη hb vb (half_pos hε) hbound
  obtain ⟨s,hs,hP,hQ,hp,hq,hP',hQ',hleft,hright,_,hpq⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0).and
      ((H.and (J.and (perturb_endpoints hΩ hu hv a b hε h))).filter_mono
        nhdsWithin_le_nhds)).exists
  let P := perturbForm A a (-s)
  let Q := perturbForm B b (-s)
  let p := perturbPotential u a s
  let q := perturbPotential v b s
  let δ := s * (ε/2) / (1+s)
  have spos : 0 < s := hs
  have dpos : 0 < δ := by unfold δ; positivity
  obtain ⟨l,k,ml,mk,bl,bk,il,ik,ord,spd⟩ :=
    hseg P Q p q hP' hQ' (M+2) hpq δ dpos
  let x := ∫ y, l y ∂kahlerVolume P
  let z := ∫ y, k y ∂kahlerVolume Q
  let L := ∫ y, (r - globalScalar P y) * l y ∂kahlerVolume P
  let R := ∫ y, (r - globalScalar Q y) * k y ∂kahlerVolume Q
  have H₁ : |L + s * ((∫ y, l y ∂μ) - x)| ≤ s * (ε/2) :=
    hP spos l ml.aestronglyMeasurable bl
  have J₁ : |R + s * ((∫ y, k y ∂μ) - z)| ≤ s * (ε/2) :=
    hQ spos k mk.aestronglyMeasurable bk
  have dcalc : δ * (1+s) = s * (ε/2) := div_mul_cancel₀ _ (by positivity)
  change L ≤ R + δ at ord
  change z ≤ x + δ at spd
  refine ⟨⟨p,q,envelope Ω p q (1/2),l,k,L,R + s * (x-z) + δ*(1+s),x,s,spos,
    hleft,hright,?_,il,ik,?_,?_,?_,?_,?_⟩⟩
  · intro y
    exact (midpoint_contraction hp hq hU hV hleft hright y).trans (le_of_eq (by ring))
  · exact Integrable.of_bound ml.aestronglyMeasurable (M+2+1)
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using bl y))
  · exact Integrable.of_bound mk.aestronglyMeasurable (M+2+1)
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using bk y))
  · linarith only [ord,mul_le_mul_of_nonneg_left spd spos.le]
  · exact H₁.trans (mul_le_mul_of_nonneg_left (half_le_self hε.le) spos.le)
  · obtain ⟨lo,hi⟩ := abs_le.mp J₁
    apply abs_le.mpr
    constructor <;> linarith only [lo,hi,dcalc,mul_pos spos hε]

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
