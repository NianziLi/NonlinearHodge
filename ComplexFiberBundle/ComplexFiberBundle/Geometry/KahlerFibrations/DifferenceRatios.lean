import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionSamples

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n


variable {κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {H : TotalLineAtlas X κ} {j : B → Y → X.carrier}

namespace DifferenceRatios

theorem overlap {a b c d h k l w z : ℂ}
    (hz : z ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0)
    (hu : b * l = h * a) (hv : d * l = k * c) :
    (w * b / d - 1) / z - (w * a / c - 1) / z =
      ((h / k - 1) / z) * (1 + z * ((w * a / c - 1) / z)) := by
  have he : w * b / d = h / k * (w * a / c) := by
    rw [div_mul_div_comm, div_eq_div_iff hd (mul_ne_zero hk hc)]
    calc
      _ = w * b * (d * l) := by rw [hv]
      _ = w * d * (b * l) := by ring
      _ = _ := by rw [hu]; ring
  rw [he,mul_div_cancel₀ _ hz]
  ring

theorem bound {v d : ℂ} {t M : ℝ} (ht : 0 < t) (hv : ‖v‖ ≤ M * t) :
    ‖(v / (t : ℂ)) * (1 + (t : ℂ) * d)‖ ≤ M * (1 + t * ‖d‖) := by
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h := norm_add_le (1 : ℂ) ((t : ℂ) * d)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  exact mul_le_mul ((div_le_iff₀ ht).mpr hv) h (norm_nonneg _)
    (nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hv) ht)

end DifferenceRatios

/-- Normalize a lift at one point in every fiber component and divide the remaining variation by
the real parameter. The overlap equation and estimate hold on arbitrary
sets supporting the prescribed source and target frames. -/
theorem differenceRatiosComponents {I : Type} {V : I → Set Y} {a : I → ι} {k : I → κ} {s u : B}
    (h0 : FiberLift H L (j s))
    (ha : ∀ i, V i ⊆ L.U (a i)) (hk : ∀ i, ∀ y ∈ V i, j s y ∈ H.U (k i))
    (i₀ : Y → I) (y₀ : Y → Y) (hy : ∀ z, y₀ z ∈ V (i₀ z))
    (hw : ∀ z, ∀ᶠ x in 𝓝 z, y₀ x = y₀ z ∧ i₀ x = i₀ z)
    (hfix : ∀ z, y₀ (y₀ z) = y₀ z ∧ i₀ (y₀ z) = i₀ z)
     {M t : ℝ} (ht : 0 < t)
    (hs : FiberLift H L (j (s + t • u)))
    (hk' : ∀ i, ∀ y ∈ V i, j (s + t • u) y ∈ H.U (k i))
    (hb : ∀ i l, ∀ y ∈ V i ∩ V l,
      ‖H.τ (k l) (k i) (j (s + t • u) y) / H.τ (k l) (k i) (j s y) - 1‖ ≤ M * t) :
    ∃ d : I → Y → ℂ,
      (∀ i, ∀ y ∈ V i, MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ℂ) (d i) y) ∧
      (∀ i l, ∀ y ∈ V i ∩ V l, ‖d i y - d l y‖ ≤ M * (1 + t * ‖d l y‖)) ∧
      (∀ z, d (i₀ z) (y₀ z) = 0) ∧
      ∀ i l, ∀ y ∈ V i ∩ V l, d i y - d l y =
        ((H.τ (k l) (k i) (j (s + t • u) y) / H.τ (k l) (k i) (j s y) - 1) /
          (t : ℂ)) * (1 + (t : ℂ) * d l y) := by
  obtain ⟨_,m,hm⟩ := h0
  obtain ⟨_,p,hp⟩ := hs
  have hm0 (i : I) (y : Y) (h : y ∈ V i) := hm.nz _ _ y (ha _ h) (hk i y h)
  have hp0 (i : I) (y : Y) (h : y ∈ V i) := hp.nz _ _ y (ha _ h) (hk' i y h)
  let w := fun z => m (a (i₀ z)) (k (i₀ z)) (y₀ z) / p (a (i₀ z)) (k (i₀ z)) (y₀ z)
  let d := fun i y => (w y * p (a i) (k i) y / m (a i) (k i) y - 1) / (t : ℂ)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have he (i l : I) (y : Y) (h : y ∈ V i ∩ V l) : d i y - d l y =
      ((H.τ (k l) (k i) (j (s + t • u) y) / H.τ (k l) (k i) (j s y) - 1) /
        (t : ℂ)) * (1 + (t : ℂ) * d l y) := by
    apply DifferenceRatios.overlap (l := L.τ (a l) (a i) y) ht' (hm0 l y h.2) (hm0 i y h.1)
      (H.nonzero _ _ _ (hk l y h.2) (hk i y h.1))
    · exact hp.compat _ _ _ _ y (ha l h.2) (hk' l y h.2) (ha i h.1) (hk' i y h.1)
    · exact hm.compat _ _ _ _ y (ha l h.2) (hk l y h.2) (ha i h.1) (hk i y h.1)
  refine ⟨d,?_,?_,?_,he⟩
  · intro i y h
    obtain ⟨c,hc⟩ := patchCover (n := n) y
    obtain ⟨hx,hy',hd⟩ := readSpec c hc
    have h1 := hm.hol (a i) (k i) c _ hx (hy'.symm ▸ ha i h) (hy'.symm ▸ hk i y h)
    have h2 := hp.hol (a i) (k i) c _ hx (hy'.symm ▸ ha i h) (hy'.symm ▸ hk' i y h)
    have h3 : (m (a i) (k i) ∘ c.param) (reader c y) ≠ 0 := by
      rw [Function.comp_apply,hy']
      exact hm0 i y h
    let f := fun z => (w y * p (a i) (k i) z / m (a i) (k i) z - 1) / (t : ℂ)
    have h4 := ((contDiffAt_const (c := w y)).mul h2).div h1 h3
    have h5 := h4.sub (contDiffAt_const (c := (1 : ℂ)))
    have h6 : ContDiffAt ℂ ∞ (f ∘ c.param) (reader c y) :=
      h5.div (contDiffAt_const (c := (t : ℂ))) ht'
    have dh := h6.differentiableAt (by simp)
    apply (dh.mdifferentiableAt.comp y hd).congr_of_eventuallyEq
    filter_upwards [c.openImage.eventually_mem hc,hw y] with z hz hwz
    change d i z = f (c.param (reader c z))
    rw [(readSpec c hz).2.1]
    dsimp only [d,f,w]
    rw [hwz.1,hwz.2]
  · intro i l y h
    rw [he i l y h]
    exact DifferenceRatios.bound ht (hb i l y h)
  · intro z
    dsimp only [d,w]
    rw [(hfix z).1,(hfix z).2,div_mul_cancel₀ _ (hp0 _ _ (hy z)),
      div_self (hm0 _ _ (hy z)),sub_self,zero_div]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
