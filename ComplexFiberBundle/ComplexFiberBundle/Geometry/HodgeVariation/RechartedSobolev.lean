import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionOrbit
import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingFamilyVariation
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

open TensorJet

variable [CompleteSpace F] [CompactSpace S] [T2Space P]
    (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    {m : ℕ} {Ω : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    (R : Raw.Coordinates A Ω (ℂ × Z) Z)
open Exponential.UnitSection Exponential CompactJet MeasureTheory

/-- Exponential coordinates for the actual representatives, built in
the holomorphic frames of the central pair. The same field works for
every order, every component and every compact subset at once. -/
def SobolevVariation (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    (R : Raw.Coordinates A Ω (ℂ × Z) Z) (b : Fin m → ℂ) : Prop :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  ∃ Y : Raw.Coordinates B Ω (ℂ × Z) Z,
    Raw.PrincipalLaw Y H e ∧
    (∀ t ∈ Ω, FrameAtlas.Carries A B (fixedTensorAt R.J R.Φ t) (fixedTensorAt Y.J Y.Φ t)) ∧
    UnitSection.Normal C Y.J Y.Φ b U.φ ∧
    ∃ X : Base m → fields B,
      (∀ v, (X v).val = orbitField Y.K b v) ∧
      (∀ v, ∃ r ψ χ, BundleFlow B (X v).val r ψ χ ∧ SmoothIsotopy D r χ ∧
        ∀ k (y : (B.c k).target) w, HasDerivAt
          (pullPair (Y.J k) (Y.Φ k) b y.val (inChart B ψ k) w)
          (orbitMap B Y.J Y.Φ b (X v) k y w) 0) ∧
      ∀ {α : Type} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
        (i : α → κ), (∀ a, W a ⊆ (j.e (i a)).target) →
        ∀ (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
          (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ),
        ∃ y : Base m → JetSpace μ n, y b = 0 ∧
          (∀ᶠ t in 𝓝 b, t ∈ Ω ∧ DifferentiableAt ℝ y t ∧
            Rows i l (y t) (fun k x => coord C Y.J Y.Φ b k (t,x)) ∧
            ∀ a, ∀ z ∈ W a, UnitDomain C Y.J b (i a) t z) ∧
          (∀ v, Rows i l (fderiv ℝ y b v)
            (fun k x => (C.readJ Y.J b v k x,readΦ C U.φ Y.J Y.Φ b v k x))) ∧
          ∀ v, Rows i l (Complex.I • fderiv ℝ y b v - fderiv ℝ y b (Complex.I • v))
            (readValue C U.φ (orbitMap B Y.J Y.Φ b (X v)))

theorem JointVariation.sobolev (hb : b ∈ Ω) (ha : U.JointVariation pr hc hu hj R b)
    (he : ∀ i x, x ∈ (A.c i).target → ∀ y,
      R.J i (b,x) y = u.J i x y ∧ R.Φ i (b,x) y = u.Φ i x y) :
    U.SobolevVariation pr hc hu hj R b := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  obtain ⟨Y,hY,ht,_⟩ := ha
  obtain ⟨hp,_,_⟩ := U.frameAtlas_principal pr h
  have hy : FrameAtlas.Carries A B u (fixedTensorAt Y.J Y.Φ b) := by
    intro p i a hi hq T v
    obtain ⟨hj',hφ'⟩ := ht b hb p i a hi hq v
    obtain ⟨h₁,h₂⟩ := he i _ ((A.c i).map_source hi) v
    rw [← h₁,← h₂]
    exact ⟨hj',hφ'⟩
  have hn : UnitSection.Normal C Y.J Y.Φ b U.φ := by
    constructor
    · intro i z hz v
      exact (U.unit_tensors pr h hc hu hy i (axis H e z)
        ⟨hz,(H.c e).map_source hc.identityChart⟩ v).1
    · intro i z hz v
      have hφ := (U.unit_tensors pr h hc hu hy i (axis H e z)
        ⟨hz,(H.c e).map_source hc.identityChart⟩ v).2
      simp only [axis,(H.c e).left_inv hc.identityChart,inv_one,hc.adjoint_unit] at hφ
      exact hφ
  obtain ⟨hs,_,_,_⟩ := Raw.principalTensors Y hY hc hp
  let X : Base m → fields B := fun v => ⟨orbitField Y.K b v,induced hs hb v⟩
  refine ⟨Y,hY,ht,hn,X,fun _ => rfl,?_,?_⟩
  · intro v
    have hX : Field B (X v).val := (X v).property
    obtain ⟨r,ψ,χ,hf⟩ := bundleFlow hX
    exact ⟨r,ψ,χ,hf,smoothDescent hp hf,TensorJet.derivative hs hb (X v) hf⟩
  · intro α _ W _ i w l μ _ n
    exact UnitSection.sobolev_orbit C hs hb hn i w l μ n

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
