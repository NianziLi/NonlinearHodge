import NonlinearBKNMorphism.Analysis.ChernLu.CurveIntegral
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernIso
import NonlinearBKNMorphism.Cohomology.Sections.PowerClass
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Metric independence of the tangent degree of a curve

Two unitary choices at chart centres differ by constant scalars. The
resulting holomorphic frame isomorphism changes the Chern form by an
exact form. The zero-th base powers agree.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)
    (Ψ : Subfibrations.TwoForm B S) (hΨ : Hermitian (baseComplex B S) Ψ)

attribute [local instance] complexAtlas realAtlas realFinite

section Line

variable [Unique (Index B)]

def frameScale (i : S) := coeff Ψ hΨ i (unitaryFrame Ω hΩ i default)

theorem scaled_frame (i s : S) :
    frameScale Ω hΩ Ψ hΨ i • frame Ψ hΨ i s = frame Ω hΩ i s := by
  rw [frameScale,frame,← map_smul,coeff_mul]
  rfl

def mixed (i j s : S) := frameScale Ω hΩ Ψ hΨ j * change Ψ hΨ i j s

theorem mixed_frame (i j s : S)
    (hi : s ∈ (chartAt B i).source) (hj : s ∈ (chartAt B j).source) :
    mixed Ω hΩ Ψ hΨ i j s • frame Ψ hΨ i s = frame Ω hΩ j s := by
  rw [mixed,mul_smul,change_frame Ψ hΨ i j s hi hj,scaled_frame]

def frameIso : Line.Atlas.FrameIso (tangent Ω hΩ) (tangent Ψ hΨ) where
  u := mixed Ω hΩ Ψ hΨ
  regular i j s hi hj := by
    have hc : Line.Regular (B := B) (fun _ : S => frameScale Ω hΩ Ψ hΨ j) s :=
      ⟨contMDiffAt_const,fun _ => by
        simp only [D,mfderiv_const]
        change (0 : ℂ) = I * 0
        rw [mul_zero]⟩
    exact hc.mul (change_regular Ψ hΨ i j s hi hj)
  ne i j s hi hj := by
    intro he
    have h := mixed_frame Ω hΩ Ψ hΨ i j s hi hj
    rw [he,zero_smul] at h
    exact frame_ne Ω hΩ j s hj h.symm
  left i j k s hi hj hk := by
    change change Ψ hΨ i j s * mixed Ω hΩ Ψ hΨ j k s = mixed Ω hΩ Ψ hΨ i k s
    apply smul_left_injective ℂ (frame_ne Ψ hΨ i s hi)
    dsimp only
    rw [mul_comm,mul_smul,change_frame Ψ hΨ i j s hi hj,
      mixed_frame Ω hΩ Ψ hΨ j k s hj hk,mixed_frame Ω hΩ Ψ hΨ i k s hi hk]
  right i j k s hi hj hk := by
    change mixed Ω hΩ Ψ hΨ i j s * change Ω hΩ j k s = mixed Ω hΩ Ψ hΨ i k s
    apply smul_left_injective ℂ (frame_ne Ψ hΨ i s hi)
    dsimp only
    rw [mul_comm,mul_smul,mixed_frame Ω hΩ Ψ hΨ i j s hi hj,
      change_frame Ω hΩ j k s hj hk,mixed_frame Ω hΩ Ψ hΨ i k s hi hk]

end Line

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

theorem tangentDegree_independent (hn : Module.finrank ℂ B = 1) :
    tangentDegree Ω hΩ hn = tangentDegree Ψ hΨ hn := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  have hp : 0 < Module.finrank ℂ B := by rw [hn]; decide
  have hs : SamePowerClass Ω Ψ (Module.finrank ℂ B - 1) := by
    rw [hn]
    exact ⟨closedPowerOn_zero Ω,closedPowerOn_zero Ψ,True.intro⟩
  exact twoDegree_cohomological hΩ hΨ (tangent Ω hΩ).smooth_c₁
    (tangent Ω hΩ).closed_c₁ hp (tangent Ψ hΨ).smooth_c₁
    (frameIso Ω hΩ Ψ hΨ).c₁_exact hs

/-- The Euler number may be computed with any reference metric. -/
theorem area_of_reference_degree (hn : Module.finrank ℂ B = 1)
    {genus : ℕ} (hK : ∀ s, gaussian Ω hΩ s = -1)
    (hc : tangentDegree Ψ hΨ hn = 2 - 2 * genus) :
    (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1) :=
  area_of_degree Ω hΩ hn hK ((tangentDegree_independent Ω hΩ Ψ hΨ hn).trans hc)

end NonlinearBKNMorphism.ChernLu.Normal.Curve
