import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionVariation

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

namespace Variation

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {U : Set B}
  {H : TotalLineAtlas X κ} {L : LineAtlas n Y ι}
  {j : B → Y → X.carrier} {s u : B}

local notation "Z" => Coord n

/-- A scalar logarithmic derivative is the limit of the relative
difference quotients. -/
theorem relativeLimit {a : B → ℂ} (da : DifferentiableAt ℝ a s)
    (ha : a s ≠ 0) (u : B) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (pos : ∀ m, 0 < t m) :
    Tendsto (fun m => (a (s + t m • u) / a s - 1) / (t m:ℂ)) atTop
      (𝓝 (fderiv ℝ a s u / a s)) := by
  have du : HasDerivAt (fun v : ℝ => s + v • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add s
  have ds : HasFDerivAt a (fderiv ℝ a s) (s + (0:ℝ) • u) := by
    simpa using da.hasFDerivAt
  have d := ds.comp_hasDerivAt (f := fun v : ℝ => s + v • u) 0 du
  have ht' : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun m => (pos m).ne'⟩
  apply ((d.tendsto_slope_zero.comp ht').div_const (a s)).congr'
  apply Eventually.of_forall
  intro m
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_inv]
  have hm : (t m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos m).ne'
  field_simp

omit [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem cocycleLimit {k l : κ} {y : Y} {t : ℕ → ℝ} {p q : ℕ → ℂ} {a b : ℂ}
    (hd : DifferentiableAt ℝ (fun z => H.τ k l (j z y)) s)
    (hn : H.τ k l (j s y) ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ m, 0 < t m)
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 b))
    (eq : ∀ᶠ m in atTop, p m - q m =
      ((H.τ k l (j (s + t m • u) y) / H.τ k l (j s y) - 1) / (t m:ℂ)) *
        (1 + (t m:ℂ) * q m)) :
    a - b = dTau H j s u k l y := by
  have hz : Tendsto (fun m => (1:ℂ) + (t m:ℂ) * q m) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℂ))).add ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul hq)
  have h := (relativeLimit hd hn u ht pos).mul hz
  rw [mul_one] at h
  exact tendsto_nhds_unique (hp.sub hq) (h.congr' (eq.mono fun _ hz => hz.symm))

end Variation
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
