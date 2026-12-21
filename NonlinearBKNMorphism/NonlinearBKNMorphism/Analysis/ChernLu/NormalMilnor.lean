import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# The sectional Toledo number for a suspension over a curve

The area normalization is a Gauss–Bonnet input. The section may be
flat. The estimate uses the dimension bound on the rank directly.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open MeasureTheory
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η) {κ : ℝ}
    (hd : Subfibrations.ClosedTwo η)
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

def sectionalToledo : ℝ :=
  (2 * Real.pi)⁻¹ * wedgeDegree Ω hΩ (sectionTwo A u η)

variable [CompactSpace S] [T2Space S] {genus : ℕ}
    (hn : Module.finrank ℂ B = 1)
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1)) (hk : 0 < κ) (hc : sectionalBound η hη κ)

include C H hH hi hd hn hvol hb hk hc in
/-- Corollary 3.23. For a holomorphic section the Toledo number is
nonnegative and bounded by the normalized hyperbolic area. -/
theorem sectional_milnor_wood :
    0 ≤ sectionalToledo A u Ω hΩ η ∧ sectionalToledo A u Ω hΩ η ≤ (genus - 1) / κ := by
  let a := metricAtlas A H C u Ω hΩ η hη hH hi
  let ν := wedgeVolume Ω hΩ
  let _ : IsLocallyFiniteMeasure ν := by
    unfold ν
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  have hr (s : S) : Module.finrank ℂ (Submodule.span ℂ (Set.range (a.v s))) ≤ 1 :=
    (Schwarz.rank_le a.v s).trans ((verticalRank_eq A H C hH u Ω hΩ η hη hi).symm.le.trans
      ((verticalRank_le A H C hH u).trans_eq hn))
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  have h := Schwarz.integratedRoyden (unitaryFrame Ω hΩ) a.v ν
    (fun s => Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose))
    hn' a.smooth_energy (royden_identity A H C hH u Ω hΩ η hη hi hd)
    a.grad_nonneg (μ := 1) zero_le_one (a.base_bound hb) hk
    (fun _ => sectional_test η hη hd hc _) (d := 1) zero_lt_one hr
  have he := sectionDegree_eq A H C hH u Ω hΩ η hη hi hn'
  have h₀ := h.2.1
  have h₁ := h.2.2
  change 0 ≤ Bochner.degree (wedgeVolume Ω hΩ) (unitaryFrame Ω hΩ)
    (Schwarz.pulledForm (unitaryFrame Ω hΩ) a.v) at h₀
  unfold sectionalToledo
  rw [he]
  refine ⟨mul_nonneg (by positivity) h₀, ?_⟩
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq ?_
  unfold ν
  rw [hvol, hn]
  push_cast
  field_simp
  ring

omit [ContinuousConstSMul Γ P.carrier] [CompactSpace S] [T2Space S]
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include hn in
theorem sectionalToledo_neg :
    sectionalToledo A u Ω hΩ (-η) = -sectionalToledo A u Ω hΩ η := by
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  have he : sectionTwo A u (-η) = -sectionTwo A u η := rfl
  unfold sectionalToledo
  rw [wedgeDegree_eq_degree hΩ hn', wedgeDegree_eq_degree hΩ hn', he]
  simp [Bochner.degree, Bochner.contraction, neg_div, integral_neg]

include C H hH hi hd hn hvol hb hk hc in
/-- When the holomorphic presentation is the conjugate one, the
original form is the negative of the form in that presentation. -/
theorem sectional_milnor_wood_neg :
    -((genus - 1 : ℝ) / κ) ≤ sectionalToledo A u Ω hΩ (-η) ∧
      sectionalToledo A u Ω hΩ (-η) ≤ 0 := by
  have h := sectional_milnor_wood A H C hH u Ω hΩ η hη hi hd hn hvol hb hk hc
  rw [sectionalToledo_neg A u Ω hΩ η hn]
  exact ⟨neg_le_neg h.2, neg_nonpos.mpr h.1⟩

end NonlinearBKNMorphism.ChernLu.Normal

