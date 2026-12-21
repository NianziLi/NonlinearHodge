import NonlinearBKNMorphism.Geometry.Correspondence.GeometricHarmonic

/-!
# Real curvature is a single bracket of Hamiltonian generators

We retain the two factors in the real curvature formula, with the
normalization of the real generators used in the bundle charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}

namespace Presentation

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {L E ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
  [AddCommGroup E] [Module ℂ E] {x : X}
  (c : Presentation g H θ θbar x F L E ι)

/-- Harmonic equations on the horizontal and vertical fields. -/
structure FullEquations : Prop where
  dbar : ∀ a b, ⁅c.D a,c.D b⁆ = 0
  commuting : ∀ a b, ⁅c.phi a,c.phi b⁆ = 0
  higgs : c.Higgs
  anti : ∀ a b, ⁅c.D a + c.psi a,c.D b + c.psi b⁆ = 0
  total : ∀ a b, ⁅(c.A a + c.D a) + (c.phi a + c.psi a),
    (c.A b + c.D b) + (c.phi b + c.psi b)⁆ = 0

private theorem lifts_paired (a : B) : Paired (Normalizes c.k) (c.A a) (c.D a) := by
  let r := (2 : ℝ)⁻¹
  have hn (b : B) : Normalizes c.k (r • real c.A c.D b) := by
    intro Z hZ
    have he (z : L) : r • z = (r : ℂ) • z := by
      simpa using (smul_assoc r (1 : ℂ) z).symm
    rw [he, smul_lie, ← he]
    exact c.k.smul_mem _ (c.parallel b Z hZ)
  refine ⟨r • real c.A c.D a, -(r • real c.A c.D (Complex.I • a)), hn a, ?_, ?_, ?_⟩
  · intro Z hZ
    rw [neg_lie]
    exact c.k.neg_mem (hn _ Z hZ)
  · rw [real_rotated,smul_neg,smul_comm Complex.I r,smul_smul Complex.I Complex.I,
      Complex.I_mul_I,neg_one_smul,smul_neg,neg_neg,← smul_add]
    change c.A a = r • (c.A a + c.D a + (c.A a - c.D a))
    rw [show c.A a + c.D a + (c.A a - c.D a) = c.A a + c.A a by abel,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · rw [real_rotated,smul_neg,smul_comm Complex.I r,smul_smul Complex.I Complex.I,
      Complex.I_mul_I,neg_one_smul,smul_neg,neg_neg,← smul_sub]
    change c.D a = r • (c.A a + c.D a - (c.A a - c.D a))
    rw [show c.A a + c.D a - (c.A a - c.D a) = c.D a + c.D a by abel,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private theorem generators_paired (a : B) : Paired (· ∈ c.k) (c.phi a) (-c.psi a) := by
  refine ⟨(c.U a).val, -(c.U (Complex.I • a)).val, (c.U a).property,
    c.k.neg_mem (c.U _).property, c.adapted a, ?_⟩
  rw [c.conjugate]
  abel

theorem curvature_generators (h : c.FullEquations)
    (hc : ∀ a ∈ c.k, ∀ b ∈ c.k, ⁅a,b⁆ ∈ c.k) (v w : B) :
    ⁅real c.A c.D v,real c.A c.D w⁆ =
      ⁅(2:ℝ) • (c.U (Complex.I • v)).val,(2:ℝ) • (c.U (Complex.I • w)).val⁆ := by
  have hg (a b : B) : ⁅c.D a,c.phi b⁆ = 0 := by
    rw [← lie_skew,c.pseudo_zero h.higgs,neg_zero]
  have hsum (a : B) :
      c.phi a + c.psi a = Complex.I • (-((2:ℝ) • (c.U (Complex.I • a)).val)) := by
    rw [c.adapted,c.conjugate,two_smul,smul_neg,smul_neg,smul_add]
    abel
  have e := real_curvature c.totallyReal (fun a b ha hb => hc a ha b hb)
    c.lifts_paired c.generators_paired h.dbar h.commuting hg h.anti h.total v w
  rw [hsum,hsum,smul_lie,lie_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
    neg_neg,neg_lie,lie_neg,neg_neg] at e
  exact e

theorem curvature_pair (h : c.FullEquations)
    (hc : ∀ a ∈ c.k, ∀ b ∈ c.k, ⁅a,b⁆ ∈ c.k) (v w : B) :
    ∃ Z ∈ c.k, ∃ W ∈ c.k, ⁅real c.A c.D v,real c.A c.D w⁆ = ⁅Z,W⁆ :=
  ⟨_,c.k.smul_mem _ (c.U _).property,_,c.k.smul_mem _ (c.U _).property,
    c.curvature_generators h hc v w⟩

end Presentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

omit [FiniteDimensional ℂ F] in
theorem CoefficientData.fullEquations (d : CoefficientData g H θ θbar x U ι)
    (h : ∀ i t, t ∈ U → ∀ a b, (d.coefficients i).tensors t.1 t.2 a b = 0) :
    d.presentation.FullEquations := by
  let e : CoordinatePair U ι := ⟨d.Γ,d.source⟩
  have he : e.Harmonic := h
  refine ⟨e.dbar_flat d.i d.mem he, e.commuting d.i d.mem he, (d.of_tensors h).2,
    e.total_flat d.i d.mem he false false, ?_⟩
  have hs (a : B) : d.presentation.A a + d.presentation.D a +
      (d.presentation.phi a + d.presentation.psi a) = e.T true a + e.T false a := by
    change e.A a + e.D a + (e.φ a + e.ψ a) = e.A a + e.φ a + (e.D a + e.ψ a)
    abel
  intro a b
  rw [hs,hs,add_lie,lie_add,lie_add (e.T false a)]
  simp only [e.total_flat d.i d.mem he,add_zero]

variable {W : X → Opens (B × F)} {J : X → Type j}

theorem HarmonicCharts.fullEquations (q : HarmonicCharts g H θ θbar W J) (x : X) :
    (q.presentation x).FullEquations :=
  (q.charts x).data.fullEquations (q.tensors x)

namespace GeometricData

variable {m : FiberComoment B V P.f} (d : GeometricData g H θ θbar m x U ι)

/-- The bracket condition on actual local fields suffices for closure of
the real part in the presentation. -/
theorem generators_closed
    (hk : ∀ Z ∈ d.k, ∀ W ∈ d.k, mlieBracket 𝓘(ℝ,B × V) Z W ∈ d.k) :
    ∀ a ∈ d.data.presentation.k, ∀ b ∈ d.data.presentation.k,
      ⁅a,b⁆ ∈ d.data.presentation.k := by
  rintro _ ⟨Z,hZ,rfl⟩ _ ⟨T,hT,rfl⟩
  change ⁅projectable 0 0 Z,projectable 0 0 T⁆ ∈ embed (d.charts.image d.k)
  rw [bracket_lie,mem_embed]
  exact ChartFamily.image_closed hZ hT hk

set_option maxHeartbeats 900000 in
/-- Equality on a neighborhood of the point, in the original total
space and with both generators given by the actual Higgs fields. -/
theorem curvature_generators (h : d.data.presentation.FullEquations)
    (hc : ∀ a ∈ d.data.presentation.k, ∀ b ∈ d.data.presentation.k,
      ⁅a,b⁆ ∈ d.data.presentation.k) (v w : B) :
    curvatureAxis H (P.f x) (axisCoord (P.f x) v) (axisCoord (P.f x) w) =ᶠ[𝓝 x]
      mlieBracket 𝓘(ℝ,B × V)
        ((2:ℝ) • realGenerator θ θbar (P.f x) (axisCoord (P.f x) (Complex.I • v)))
        ((2:ℝ) • realGenerator θ θbar (P.f x) (axisCoord (P.f x) (Complex.I • w))) := by
  have e := d.data.presentation.curvature_generators h hc v w
  have hU (a : B) : (2:ℝ) • (d.data.presentation.U a).val =
      projectable 0 0 ((2:ℝ) • d.R a) := by
    change (2:ℝ) • projectable 0 0 (d.R a) = _
    rw [projectable_smul,smul_zero]
  rw [d.lift_eq,d.lift_eq,hU,hU,bracket_lie,bracket_lie] at e
  have ht (a : B) : d.charts.Related
      ((2:ℝ) • realGenerator θ θbar (P.f x) (axisCoord (P.f x) (Complex.I • a)))
      0 ((2:ℝ) • d.R (Complex.I • a)) := by
    simpa only [smul_zero] using (d.generator (Complex.I • a)).smul 2
  have ha := (d.horizontal v).lie (d.horizontal w)
  rw [injective_vertical e] at ha
  exact (ha.germ (b := 0) d.i d.mem (d.covers x rfl)).symm.trans
    (((ht v).lie (ht w)).germ (b := 0) d.i d.mem (d.covers x rfl))

end GeometricData

open GeometricData

theorem HarmonicCharts.closed_of_coordinates
    {m : FiberComoment B V P.f} (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hs : PreservesFiberForm g H)
    (h : ∀ x, (q x).pair.Harmonic) (x : X) :
    let c := (HarmonicCharts.of_coordinates q hp he hl hs h).presentation x
    ∀ a ∈ c.k, ∀ b ∈ c.k, ⁅a,b⁆ ∈ c.k :=
  ((q x).geometric hp he (h x)).generators_closed ((q x).coordinates.closed he)

end NonlinearBKNMorphism.Graphs.Hamiltonian
